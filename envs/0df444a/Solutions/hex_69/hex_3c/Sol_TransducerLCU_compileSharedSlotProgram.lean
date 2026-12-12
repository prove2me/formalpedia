-- Prove2me | solution 1 for TransducerLCU.compileSharedSlotProgram
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T18:57:14.647792+00:00
-- url     : https://prove2.me/submissions/abff5fbb-3b46-479a-92f2-c56b5cb52622

import Mathlib
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix TransducerLCU

open Matrix TransducerLCU

private theorem blockDiagonalUnitary
    {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (M : B → Matrix W W ℂ) (h : ∀ b, M b ∈ Matrix.unitaryGroup W ℂ) :
    Matrix.blockDiagonal M ∈ Matrix.unitaryGroup (W × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ = 1
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have hIdentity : (fun b => M b * (M b)ᴴ) = (1 : B → Matrix W W ℂ) := by
    funext b
    exact Matrix.mem_unitaryGroup_iff.mp (h b)
  change Matrix.blockDiagonal (fun b => M b * (M b)ᴴ) = 1
  rw [hIdentity, Matrix.blockDiagonal_one]

private theorem slotUnitary
    {W Ix : Type} [Fintype W] [DecidableEq W] [DecidableEq Ix]
    {r : ℕ} (D : SharedCircuits W Ix r)
    (P : Fin r → Matrix W W ℂ) (hP : ∀ i, P i ∈ Matrix.unitaryGroup W ℂ)
    (s : D.SelIdx) : D.Q P s.1 s.2 ∈ Matrix.unitaryGroup W ℂ := by
  unfold SharedCircuits.Q
  split
  · apply Matrix.mem_unitaryGroup_iff.mpr
    change (P (D.label s.1 s.2).1)ᴴ * ((P (D.label s.1 s.2).1)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (hP _)
  · exact hP _

/-- A controlled relabelling on the label register as part of the call's placement. -/
private def slotPlacement {W S B : Type} {n : ℕ} (f : B → S ≃ S) (index : B ≃ Fin n) :
    W × (S × B) ≃ (S × W) × Fin n where
  toFun x := (((f x.2.2) x.2.1, x.1), index x.2.2)
  invFun x := (x.1.2, ((f (index.symm x.2)).symm x.1.1, index.symm x.2))
  left_inv x := by simp
  right_inv x := by simp

private theorem slotPlacement_apply {W S B : Type} {n : ℕ}
    (f : B → S ≃ S) (index : B ≃ Fin n) (x : W × (S × B)) :
    slotPlacement f index x = (((f x.2.2) x.2.1, x.1), index x.2.2) := rfl

private theorem callOp_sharedSlot
    {W Ix B : Type} [Fintype W] [DecidableEq W] [Fintype Ix] [DecidableEq Ix]
    [DecidableEq B] {r n : ℕ} (D : SharedCircuits W Ix r)
    (f : B → D.SelIdx ≃ D.SelIdx) (index : B ≃ Fin n)
    (active : B → Bool) (P : Fin r → Matrix W W ℂ) :
    callOp (slotPlacement f index) false (fun k => active (index.symm k)) (D.selQ P) =
      Matrix.blockDiagonal (fun sb : D.SelIdx × B => if active sb.2 then
        D.Q P (f sb.2 sb.1).1 (f sb.2 sb.1).2 else 1) := by
  classical
  ext x y
  rcases x with ⟨x, s, b⟩
  rcases y with ⟨y, t, c⟩
  by_cases hbc : b = c
  · subst c
    by_cases hst : s = t
    · subst t
      cases ha : active b <;>
        simp [callOp, controlledCall, slotPlacement_apply, SharedCircuits.selQ,
          Matrix.blockDiagonal_apply, Matrix.one_apply, ha]
    · cases ha : active b <;>
        simp [callOp, controlledCall, slotPlacement_apply, SharedCircuits.selQ,
          Matrix.blockDiagonal_apply, Matrix.one_apply, ha, hst]
  · simp [callOp, controlledCall, slotPlacement_apply, Matrix.blockDiagonal_apply, hbc]

private theorem foldl_blockDiagonalProduct
    {W S α : Type} [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (M : α → S → Matrix W W ℂ) (xs : List α) (init : S → Matrix W W ℂ) :
    xs.foldl (fun A k => Matrix.blockDiagonal (M k) * A) (Matrix.blockDiagonal init) =
      Matrix.blockDiagonal (fun s => xs.foldl (fun A k => M k s * A) (init s)) := by
  induction xs generalizing init with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, ← Matrix.blockDiagonal_mul, ih]

private theorem foldl_slotPairs {α β γ : Type} (f : α → β → α) (q g : γ → β)
    (ks : List γ) (start : α) :
    (ks.map (fun k => [q k, g k])).flatten.foldl f start =
      ks.foldl (fun acc k => f (f acc (q k)) (g k)) start := by
  induction ks generalizing start with
  | nil => rfl
  | cons k ks ih => simp [ih]

theorem solution
    (W Ix B : Type) [Fintype W] [DecidableEq W] [Fintype Ix] [DecidableEq Ix]
    [Fintype B] [DecidableEq B] (r L : ℕ) (D : SharedCircuits W Ix r)
    (seed : D.SelIdx) (route : Fin L → B → Option D.SelIdx)
    (G : Fin (L + 1) → B → Matrix W W ℂ)
    (hG : ∀ k b, G k b ∈ Matrix.unitaryGroup W ℂ) :
    ∃ steps : List (Step Unit (fun _ => D.SelIdx × W) (W × (D.SelIdx × B))),
      steps.countP OracleCircuit.Step.isCall = L ∧
      ∀ P : Fin r → Matrix W W ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup W ℂ) →
        ∃ M : D.SelIdx × B → Matrix W W ℂ,
          (∀ s, M s ∈ Matrix.unitaryGroup W ℂ) ∧
          steps.foldl (fun acc step =>
            OracleCircuit.stepMatrix (fun _ => D.selQ P) step * acc) 1 =
              Matrix.blockDiagonal M ∧
          ∀ b, M (seed, b) =
            circuitProd (fun k => G k b) (fun k =>
              match route k b with
              | none => 1
              | some s => D.Q P s.1 s.2) := by
  classical
  let index := Fintype.equivFin B
  let perm (k : Fin L) (b : B) : D.SelIdx ≃ D.SelIdx :=
    Equiv.swap seed ((route k b).getD seed)
  let active (k : Fin L) (b : B) : Bool := (route k b).isSome
  let call (k : Fin L) : Step Unit (fun _ => D.SelIdx × W) (W × (D.SelIdx × B)) :=
    .call () false _ (slotPlacement (perm k) index) (fun n => active k (index.symm n))
  let gate (k : Fin (L + 1)) : Step Unit (fun _ => D.SelIdx × W) (W × (D.SelIdx × B)) :=
    .gate (Matrix.blockDiagonal (fun sb => G k sb.2))
      (blockDiagonalUnitary _ (fun sb => hG k sb.2))
  let ks : List (Fin L) := List.ofFn id
  let prog := gate 0 :: (ks.map fun k => [call k, gate k.succ]).flatten
  refine ⟨prog, ?_, ?_⟩
  · have hc (k : Fin L) : OracleCircuit.Step.isCall (call k) = true := rfl
    have hg (k : Fin (L + 1)) : OracleCircuit.Step.isCall (gate k) = false := rfl
    have hcount (xs : List (Fin L)) :
        (xs.map (fun k => [call k, gate k.succ])).flatten.countP
          OracleCircuit.Step.isCall = xs.length := by
      induction xs with
      | nil => rfl
      | cons k xs ih =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
          List.countP_cons, hc, hg, if_true, Bool.false_eq_true, if_false, Nat.add_zero,
          ih, List.length_cons]
    simp only [prog, List.countP_cons, hg, Bool.false_eq_true, if_false,
      Nat.add_zero, hcount, ks, List.length_ofFn]
  · intro P hP
    let V (k : Fin L) (sb : D.SelIdx × B) : Matrix W W ℂ :=
      if active k sb.2 then D.Q P (perm k sb.2 sb.1).1 (perm k sb.2 sb.1).2 else 1
    let T (k : Fin L) (sb : D.SelIdx × B) : Matrix W W ℂ := G k.succ sb.2 * V k sb
    let M (sb : D.SelIdx × B) := ks.foldl (fun acc k => T k sb * acc) (G 0 sb.2)
    have hV (k : Fin L) (sb : D.SelIdx × B) : V k sb ∈ Matrix.unitaryGroup W ℂ := by
      dsimp only [V]
      split
      · exact slotUnitary D P hP _
      · exact (Matrix.unitaryGroup W ℂ).one_mem
    have hT (k : Fin L) (sb : D.SelIdx × B) : T k sb ∈ Matrix.unitaryGroup W ℂ :=
      (Matrix.unitaryGroup W ℂ).mul_mem (hG _ _) (hV _ _)
    have hFold (sb : D.SelIdx × B) (xs : List (Fin L)) (A : Matrix W W ℂ)
        (hA : A ∈ Matrix.unitaryGroup W ℂ) :
        xs.foldl (fun acc k => T k sb * acc) A ∈ Matrix.unitaryGroup W ℂ := by
      induction xs generalizing A with
      | nil => exact hA
      | cons k xs ih =>
        exact ih _ ((Matrix.unitaryGroup W ℂ).mul_mem (hT k sb) hA)
    refine ⟨M, fun sb => hFold sb ks _ (hG _ _), ?_, ?_⟩
    · let f := OracleCircuit.stepMatrix (W := W × (D.SelIdx × B))
          (ι := Unit) (fun _ => D.selQ P)
      have hGate (k : Fin (L + 1)) : f (gate k) = Matrix.blockDiagonal (fun sb => G k sb.2) := rfl
      have hCall (k : Fin L) : f (call k) = Matrix.blockDiagonal (V k) :=
        callOp_sharedSlot D (perm k) index (active k) P
      have hPair (k : Fin L) (A : Matrix (W × (D.SelIdx × B)) (W × (D.SelIdx × B)) ℂ) :
          f (gate k.succ) * (f (call k) * A) = Matrix.blockDiagonal (T k) * A := by
        rw [← mul_assoc, hGate, hCall, ← Matrix.blockDiagonal_mul]
      change prog.foldl (fun acc step => f step * acc) 1 = _
      dsimp only [prog]
      rw [List.foldl_cons, foldl_slotPairs, hGate, mul_one]
      simp_rw [hPair]
      exact foldl_blockDiagonalProduct T ks (fun sb => G 0 sb.2)
    · intro b
      have hSeed (k : Fin L) : V k (seed, b) =
          match route k b with
          | none => 1
          | some s => D.Q P s.1 s.2 := by
        cases hr : route k b with
        | none => simp [V, active, hr]
        | some s =>
          have hp : perm k b seed = s := by
            change Equiv.swap seed ((route k b).getD seed) seed = s
            rw [Equiv.swap_apply_left, hr]
            rfl
          change (if active k b then D.Q P (perm k b seed).1 (perm k b seed).2 else 1) = _
          rw [hp]
          simp [active, hr]
      dsimp only [M, T]
      simp_rw [hSeed]
      let step (k : Fin L) := G k.succ b * (match route k b with
        | none => 1
        | some s => D.Q P s.1 s.2)
      simpa only [ks, List.map_ofFn, Function.comp_def, id_eq, circuitProd, step] using
        (List.foldl_map (f := step) (g := fun acc x => x * acc) (l := ks) (init := G 0 b)).symm
