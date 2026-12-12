-- Prove2me | solution 1 for TransducerLCU.exactLCUWithPublicOffset
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:03:11.895095+00:00
-- url     : https://prove2.me/submissions/d240a137-9557-457a-bf7e-31b4ae375f6b

import Mathlib
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Theorems.hex_69.hex_3c.Thm_TransducerLCU_compileSharedSlotProgram
import Theorems.hex_2f.hex_57.Thm_TransducerLCU_packNamedCircuit
import Theorems.hex_54.hex_79.Thm_TransducerLCU_mixSharedBranches

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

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

open Matrix TransducerLCU

private theorem pad_foldl {M : Type} [Monoid M] {m L : ℕ} (hm : m ≤ L)
    (f : Fin L → M) (g : Fin m → M) (init : M)
    (hActive : ∀ i : Fin m, f (i.castLE hm) = g i)
    (hIdle : ∀ i : Fin L, m ≤ i.val → f i = 1) :
    (List.ofFn f).foldl (fun acc x => x * acc) init =
      (List.ofFn g).foldl (fun acc x => x * acc) init := by
  have hL : m + (L - m) = L := Nat.add_sub_of_le hm
  let f' (i : Fin (m + (L - m))) := f (i.cast hL)
  have heq : List.ofFn f = List.ofFn f' := List.ofFn_congr hL.symm f
  have hhead : (fun i : Fin m => f' (i.castLE (Nat.le_add_right m (L - m)))) = g := by
    funext i
    exact hActive i
  have htail : (fun i : Fin (L - m) => f' (i.natAdd m)) = fun _ => 1 := by
    funext i
    apply hIdle
    exact Nat.le_add_right _ _
  have hid (l : List M) (A : M) (h : ∀ x ∈ l, x = 1) :
      l.foldl (fun acc x => x * acc) A = A := by
    induction l generalizing A with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, h x (List.mem_cons_self ..), one_mul]
      exact ih A (fun x hx => h x (List.mem_cons_of_mem _ hx))
  rw [heq, List.ofFn_add, hhead, htail, List.foldl_append]
  apply hid
  simp [List.ofFn_const]

private theorem padded_circuitProd
    {W : Type} [Fintype W] [DecidableEq W] {m L : ℕ} (hm : m ≤ L)
    (G : Fin (m + 1) → Matrix W W ℂ) (O : Fin m → Matrix W W ℂ) :
    circuitProd (L := L)
      (fun k => if hk : k.val ≤ m then G ⟨k.val, Nat.lt_succ_of_le hk⟩ else 1)
      (fun k => if hk : k.val < m then O ⟨k.val, hk⟩ else 1) =
    circuitProd G O := by
  unfold circuitProd
  simp only [Fin.val_zero, Nat.zero_le, Fin.mk_zero]
  apply pad_foldl hm
  · intro i
    simp [Fin.val_succ, Nat.succ_le_of_lt i.isLt, i.isLt]
    rfl
  · intro i hi
    have h₁ : ¬ i.val + 1 ≤ m := by omega
    have h₂ : ¬ i.val < m := Nat.not_lt_of_ge hi
    simp [Fin.val_succ, h₁, h₂]


private theorem foldl_replicate_one {M : Type} [Monoid M] (n : ℕ) (init : M) :
    (List.replicate n (1 : M)).foldl (fun acc x => x * acc) init = init := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

private theorem finishSharedLCU
    {Sys Sig Ix Slots : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] [Fintype Slots] [DecidableEq Slots]
    {r : ℕ} (D : SharedCircuits (Sig × Sys) Ix r) (sig0 : Sig) (seed : Slots)
    (F : Matrix Sys Sys ℂ) (v : Ix → ℝ)
    (hF : ‖F‖ ≤ 1 / 2) (hv : ∀ j, 0 ≤ v j) (hSum : ∑ j, v j ≤ 1 / 2)
    (steps : List (Step Unit (fun _ => D.SelIdx × (Sig × Sys))
      ((Sig × Sys) × (Slots × (Bool × Option (Option Ix))))))
    (hq : steps.countP OracleCircuit.Step.isCall ≤ D.Cmax)
    (hsteps : ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ),
      (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
      ∃ M : Slots × (Bool × Option (Option Ix)) → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ s, M s ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) ∧
        steps.foldl (fun acc step =>
          OracleCircuit.stepMatrix (fun _ => D.selQ P) step * acc) 1 = Matrix.blockDiagonal M ∧
        (∀ bit, M (seed, (bit, none)) = 1 ∧ M (seed, (bit, some none)) = 1) ∧
        ∀ j, M (seed, (false, some (some j))) = D.U P j) :
    ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
      (circ.queryCount : ℝ) ≤ D.Cmax ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
          (F + ∑ j, (v j : ℂ) • blockOf (D.U P j) sig0) := by
  classical
  obtain ⟨prep, post, hprep, hpost, hmix⟩ :=
    mixSharedBranches Sys Sig Ix Slots sig0 seed F v hF hv hSum
  let Spec := Slots × (Bool × Option (Option Ix))
  let Anc := Sig × Spec
  let R := (Sig × Sys) × Spec
  let layout : Anc × Sys ≃ R :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let full : List (Step Unit (fun _ => D.SelIdx × (Sig × Sys)) R) :=
    Step.gate prep hprep :: (steps ++ [Step.gate post hpost])
  obtain ⟨circ, hcount, hPack⟩ :=
    packNamedCircuit Unit Anc Sys R (fun _ => D.SelIdx × (Sig × Sys))
      (sig0, (seed, (false, none))) layout full
  refine ⟨circ, ?_, ?_⟩
  · have hc : circ.queryCount ≤ D.Cmax := by
      rw [hcount]
      simpa [full, List.countP_cons, OracleCircuit.Step.isCall] using hq
    exact_mod_cast hc
  · intro P hP
    obtain ⟨M, hM, heval, hIdle, hLive⟩ := hsteps P hP
    obtain ⟨hUnitary, hBlock⟩ := hPack (fun _ => D.selQ P)
    let evalStep := OracleCircuit.stepMatrix (W := R) (ι := Unit) (fun _ => D.selQ P)
    have hpre (xs : List (Step Unit (fun _ => D.SelIdx × (Sig × Sys)) R))
        (start right : Matrix R R ℂ) :
        xs.foldl (fun A st => evalStep st * A) (start * right) =
          xs.foldl (fun A st => evalStep st * A) start * right := by
      induction xs generalizing start with
      | nil => rfl
      | cons s xs ih => simp only [List.foldl_cons, ← mul_assoc, ih]
    have hfull : full.foldl (fun A st => evalStep st * A) 1 =
        post * Matrix.blockDiagonal M * prep := by
      dsimp only [full]
      rw [List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hinit : evalStep (Step.gate prep hprep) * 1 = 1 * prep := by
        change prep * 1 = 1 * prep
        simp
      rw [hinit, hpre]
      change post * (steps.foldl (fun A st => evalStep st * A) 1 * prep) = _
      rw [heval, mul_assoc]
    have hblockEq := hmix M hIdle
    simp_rw [hLive] at hblockEq
    change IsBlockEncoding 1 0 (circ.eval (fun _ => D.selQ P)) 0 _
    refine ⟨hUnitary.mpr ?_, by norm_num, ?_⟩
    · change full.foldl (fun A st => evalStep st * A) 1 ∈ Matrix.unitaryGroup R ℂ
      rw [hfull]
      exact (Matrix.unitaryGroup R ℂ).mul_mem
        ((Matrix.unitaryGroup R ℂ).mul_mem hpost (blockDiagonalUnitary M hM)) hprep
    · have hExtract : blockOf (circ.eval (fun _ => D.selQ P)) 0 =
          F + ∑ j, (v j : ℂ) • blockOf (D.U P j) sig0 := by
        refine hBlock.trans ?_
        change (full.foldl (fun A st => evalStep st * A) 1).submatrix _ _ = _
        rw [hfull]
        exact hblockEq
      rw [hExtract, Complex.ofReal_one, one_smul, sub_self, norm_zero]

theorem solution
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (v : Ix → ℝ)
    (hF : ‖F‖ ≤ 1 / 2) (hv : ∀ j, 0 ≤ v j) (hSum : ∑ j, v j ≤ 1 / 2) :
    ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
      (circ.queryCount : ℝ) ≤ D.Cmax ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
          (F + ∑ j, (v j : ℂ) • blockOf (D.U P j) sig0) := by
  classical
  let W := Sig × Sys
  let B := Bool × Option (Option Ix)
  by_cases hs : Nonempty D.SelIdx
  · let seed := Classical.choice hs
    let route (k : Fin D.Cmax) (b : B) : Option D.SelIdx :=
      match b.2 with
      | some (some j) => if hk : k.val < D.C j then some ⟨j, ⟨k.val, hk⟩⟩ else none
      | _ => none
    let G (k : Fin (D.Cmax + 1)) (b : B) : Matrix W W ℂ :=
      match b.2 with
      | some (some j) => if hk : k.val ≤ D.C j then D.G j ⟨k.val, Nat.lt_succ_of_le hk⟩ else 1
      | _ => 1
    have hG (k) (b) : G k b ∈ Matrix.unitaryGroup W ℂ := by
      rcases b with ⟨b, _ | (_ | j)⟩
      · exact (Matrix.unitaryGroup W ℂ).one_mem
      · exact (Matrix.unitaryGroup W ℂ).one_mem
      · dsimp [G]
        split
        · exact D.G_unitary _ _
        · exact (Matrix.unitaryGroup W ℂ).one_mem
    obtain ⟨steps, hq, hstep⟩ := compileSharedSlotProgram W Ix B r D.Cmax D seed route G hG
    refine finishSharedLCU D sig0 seed F v hF hv hSum steps hq.le ?_
    intro P hP
    obtain ⟨M, hM, heval, hProd⟩ := hstep P hP
    have idle (b : B) (h : b.2 = none ∨ b.2 = some none) : M (seed, b) = 1 := by
      rw [hProd]
      rcases h with hx | hx <;> simp [G, route, hx, circuitProd, List.ofFn_const, foldl_replicate_one]
    refine ⟨M, hM, heval, fun bit => ⟨idle _ (Or.inl rfl), idle _ (Or.inr rfl)⟩, ?_⟩
    intro j
    rw [hProd]
    have hle : D.C j ≤ D.Cmax := Finset.le_sup (f := D.C) (Finset.mem_univ j)
    convert! padded_circuitProd hle (D.G j) (D.Q P j) using 2
    funext k
    by_cases hk : k.val < D.C j <;> simp [route, hk]
  · have hZero (j : Ix) : D.C j = 0 := by
      by_contra h
      exact hs ⟨⟨j, ⟨0, Nat.zero_lt_of_ne_zero h⟩⟩⟩
    let M (s : Unit × B) : Matrix W W ℂ :=
      match s.2.2 with
      | some (some j) => D.G j 0
      | _ => 1
    have hM (s) : M s ∈ Matrix.unitaryGroup W ℂ := by
      rcases s with ⟨_, bit, _ | (_ | j)⟩
      · exact (Matrix.unitaryGroup W ℂ).one_mem
      · exact (Matrix.unitaryGroup W ℂ).one_mem
      · exact D.G_unitary _ _
    let steps : List (Step Unit (fun _ => D.SelIdx × W) (W × (Unit × B))) :=
      [Step.gate (Matrix.blockDiagonal M) (blockDiagonalUnitary M hM)]
    refine finishSharedLCU D sig0 () F v hF hv hSum steps (Nat.zero_le _) ?_
    intro P _
    refine ⟨M, hM, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
    · change Matrix.blockDiagonal M * 1 = _
      rw [mul_one]
    · intro j
      have hList : List.ofFn (fun k : Fin (D.C j) => D.G j k.succ * D.Q P j k) = [] :=
        List.eq_nil_of_length_eq_zero (by simp [hZero])
      simp [M, SharedCircuits.U, circuitProd, hList]
