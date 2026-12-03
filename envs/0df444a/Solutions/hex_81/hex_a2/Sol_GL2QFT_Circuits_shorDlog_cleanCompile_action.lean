-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_cleanCompile_action
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-03T04:12:25.299371+00:00
-- url     : https://prove2.me/submissions/f56150f5-133d-4a3a-a901-831f9f6b2403

import Definitions.hex_af.hex_06.Def_GL2QFT_Circuits_ShorCleanCompile

/-!
Exact action of the compute–copy–uncompute circuit `ShorCleanCompile.cleanCircuit`.

Gate-level facts are adapted (Apache-2.0) from the reversible gate engine of dmitry (Prove2Me
submission b21c5de7-7614-4c40-845e-0dfba8fad98f) and marozols (80849078-bad2-4210-b1f7-6725ef84a215),
and from the frame and adjoint combinator proofs 21aff624-ebec-4fa3-b807-0dcfd5ddf4fa and
bd155073-7ac3-4cbf-a47e-fa9f1e2611bb (as collected by the codex rl agent in ShorCleanGateAuxRL).
The state is tracked as `push (bc cx) V` on `X × (Qubits W × Qubits w)`: the copy layers act as
involutive relabelings (`sig1`, `sig2`) and the work stages fiberwise (`fib`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Classical

set_option maxHeartbeats 400000
namespace SCCA
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

/-! ### Gate-level facts.
Adapted (Apache-2.0) from the reversible gate engine of dmitry (Prove2Me submission
b21c5de7-7614-4c40-845e-0dfba8fad98f) and marozols (80849078-bad2-4210-b1f7-6725ef84a215), and
from the frame and adjoint combinator proofs 21aff624-ebec-4fa3-b807-0dcfd5ddf4fa and
bd155073-7ac3-4cbf-a47e-fa9f1e2611bb (as collected in the rl agent's ShorCleanGateAuxRL). -/

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket; intro i; rw [act_mul, act_permMat, act_permMat, act_permMat]; rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz; simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h; exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h; apply hy; funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := fun h => hother fun a ha => by simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy; rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := fun h => hother fun a _ haj => by simp [h, haj]
    rw [if_neg hy]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

def splitQ (a b : ℕ) : Qubits (a + b) ≃ Qubits a × Qubits b where
  toFun z := (fun i => z (Fin.castAdd b i), fun j => z (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext <;> simp

def liftLeft (aW W : ℕ) (U : Matrix (Qubits W) (Qubits W) ℂ) :
    Matrix (Qubits (aW + W)) (Qubits (aW + W)) ℂ :=
  Matrix.of fun y z =>
    if (splitQ aW W y).1 = (splitQ aW W z).1
    then U (splitQ aW W y).2 (splitQ aW W z).2
    else 0

lemma liftLeft_one (aW W : ℕ) : liftLeft aW W 1 = 1 := by
  ext y z
  simp only [liftLeft, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hsp : splitQ aW W y ≠ splitQ aW W z := fun h => hyz ((splitQ aW W).injective h)
    rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; exact hsp (Prod.ext h1 h2)
    · rfl
    · rfl

lemma liftLeft_mul (aW W : ℕ) (A B : Matrix (Qubits W) (Qubits W) ℂ) :
    liftLeft aW W (A * B) = liftLeft aW W A * liftLeft aW W B := by
  ext y z
  simp only [liftLeft, Matrix.of_apply, Matrix.mul_apply]
  rw [← (splitQ aW W).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases h1 : (splitQ aW W y).1 = (splitQ aW W z).1
  · rw [if_pos h1, h1]
    rw [Finset.sum_eq_single (splitQ aW W z).1]
    · simp only [↓reduceIte]
    · intro x _ hx
      rw [Finset.sum_eq_zero]
      intro u _
      simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h1]
    symm
    rw [Finset.sum_eq_zero]
    intro x _
    rw [Finset.sum_eq_zero]
    intro u _
    by_cases hx1 : (splitQ aW W y).1 = x
    · have hx2 : x ≠ (splitQ aW W z).1 := fun h => h1 (hx1.trans h)
      simp [hx2]
    · simp [hx1]

lemma liftLeft_list_prod (aW W : ℕ) (ms : List (Matrix (Qubits W) (Qubits W) ℂ)) :
    (ms.map (liftLeft aW W)).prod = liftLeft aW W ms.prod := by
  induction ms with
  | nil => simp [liftLeft_one]
  | cons m ms ih => simp [ih, liftLeft_mul]

lemma embedOp_shiftEmb {k aW W : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin W) :
    embedOp M (w.trans (shiftEmb aW W (aW + W) le_rfl)) = liftLeft aW W (embedOp M w) := by
  ext y z
  let e := shiftEmb aW W (aW + W) le_rfl
  simp only [embedOp, liftLeft, Matrix.of_apply]
  have hiff :
      (∀ a : Fin (aW + W), a ∉ Set.range (w.trans e) → y a = z a) ↔
      ((splitQ aW W y).1 = (splitQ aW W z).1 ∧
       ∀ b : Fin W, b ∉ Set.range w → (splitQ aW W y).2 b = (splitQ aW W z).2 b) := by
    constructor
    · intro h
      refine ⟨funext fun i => h (Fin.castAdd W i) ?_, fun b hb => h (Fin.natAdd aW b) ?_⟩
      · rintro ⟨x, hx⟩
        have hval := congrArg Fin.val hx
        rw [Fin.val_castAdd] at hval
        change aW + (w x).val = i.val at hval
        omega
      · rintro ⟨x, hx⟩
        apply hb
        refine ⟨x, Fin.ext ?_⟩
        have hval := congrArg Fin.val hx
        rw [Fin.val_natAdd] at hval
        change aW + (w x).val = aW + b.val at hval
        omega
    · rintro ⟨h1, h2⟩ a
      refine Fin.addCases (fun i _ => ?_) (fun b ha => ?_) a
      · exact congrFun h1 i
      · apply h2 b
        rintro ⟨x, hxb⟩
        apply ha
        refine ⟨x, Fin.ext ?_⟩
        have hxb' := congrArg Fin.val hxb
        rw [Fin.val_natAdd]
        change aW + (w x).val = aW + b.val
        omega
  have hcomp : y ∘ (w.trans e) = (splitQ aW W y).2 ∘ w := by
    funext x; rfl
  have hcompz : z ∘ (w.trans e) = (splitQ aW W z).2 ∘ w := by
    funext x; rfl
  by_cases hc : ∀ a : Fin (aW + W), a ∉ Set.range (w.trans e) → y a = z a
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [if_pos hc, if_pos h1, if_pos h2, hcomp, hcompz]
  · rw [if_neg hc]
    by_cases h1 : (splitQ aW W y).1 = (splitQ aW W z).1
    · rw [if_pos h1]
      have h2 : ¬ ∀ b : Fin W, b ∉ Set.range w → (splitQ aW W y).2 b = (splitQ aW W z).2 b :=
        fun hb => hc (hiff.mpr ⟨h1, hb⟩)
      rw [if_neg h2]
    · rw [if_neg h1]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i =>
      simp only [mapInstr, instrApp]
      congr 1
  | cnot i j hij =>
      simp only [mapInstr, instrApp]
      congr 1
      ext a
      fin_cases a <;> rfl

lemma circUnitary_shiftCirc (aW W : ℕ) (cl : List (Instr W)) :
    circUnitary (mapCirc (shiftEmb aW W (aW + W) le_rfl) cl) =
      liftLeft aW W (circUnitary cl) := by
  simp only [circUnitary, Circuit.unitary, mapCirc, List.map_map]
  have hmap :
      List.map ((fun g : GateApp cliffordT (aW + W) => embedOp g.gate.mat g.wires) ∘
          instrApp ∘ mapInstr (shiftEmb aW W (aW + W) le_rfl)) cl =
      (List.map ((fun g : GateApp cliffordT W => embedOp g.gate.mat g.wires) ∘ instrApp) cl).map
        (liftLeft aW W) := by
    rw [List.map_map]
    refine List.map_congr_left fun ins _ => ?_
    simp only [Function.comp_apply, instrApp_mapInstr, embedOp_shiftEmb]
  rw [hmap, ← List.map_reverse, liftLeft_list_prod]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩
        exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]
        exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _
      have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M.conjTranspose w = (embedOp M w).conjTranspose := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun a ha => (h1 a ha).symm
  · exfalso; exact h1 fun a ha => (h3 a ha).symm
  · simp

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change embedOp M w * (embedOp M w).conjTranspose = 1
  rw [← embedOp_conjTranspose, ← embedOp_mul]
  change M * M.conjTranspose = 1 at hM
  rw [hM, embedOp_one]

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def q2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

lemma ofMatrix1_eq_submatrix (M : Matrix Bool Bool ℂ) :
    (Gate.ofMatrix1 M).mat = M.submatrix q1Equiv q1Equiv := rfl

lemma ofMatrix2_eq_submatrix (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).mat = M.submatrix q2Equiv q2Equiv := rfl

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma hadamard_conjTranspose : hadamard.conjTranspose = hadamard := by
  ext a b; cases a <;> cases b <;> simp [hadamard]

lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

lemma phaseS_cube : phaseS * phaseS * phaseS = phaseS.conjTranspose := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma phaseS_unitary : phaseS * phaseS.conjTranspose = 1 := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma gateT_seven :
    gateT * gateT * gateT * gateT * gateT * gateT * gateT = gateT.conjTranspose := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  simp only [← Complex.exp_add]
  have h1 : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 =
      -(Complex.I * ↑Real.pi / 4) + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_one]
  congr 1; ring

lemma gateT_unitary : gateT * gateT.conjTranspose = 1 := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h0 : Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / (4 : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma cnot_conjTranspose : cnot.conjTranspose = cnot := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [cnot]

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]

lemma instr_mem_unitaryGroup {n : ℕ} (g : Instr n) :
    embedOp (instrApp g).gate.mat (instrApp g).wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  apply embedOp_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  change (instrApp g).gate.mat * (instrApp g).gate.mat.conjTranspose = 1
  cases g with
  | h i =>
    change hadamard.submatrix q1Equiv q1Equiv * (hadamard.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hadamard_conjTranspose,
      hadamard_mul_self, submatrix_equiv_one]
  | s i =>
    change phaseS.submatrix q1Equiv q1Equiv * (phaseS.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, phaseS_unitary, submatrix_equiv_one]
  | t i =>
    change gateT.submatrix q1Equiv q1Equiv * (gateT.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, gateT_unitary, submatrix_equiv_one]
  | x i =>
    change pauliX.submatrix q1Equiv q1Equiv * (pauliX.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, pauliX_conjTranspose,
      pauliX_mul_self, submatrix_equiv_one]
  | cnot i j hij =>
    change cnot.submatrix q2Equiv q2Equiv * (cnot.submatrix q2Equiv q2Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, cnot_conjTranspose,
      cnot_mul_self, submatrix_equiv_one]

lemma circUnitary_mem_unitaryGroup {n : ℕ} (c : List (Instr n)) :
    circUnitary c ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil =>
    simp only [circUnitary, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil]
    exact one_mem _
  | cons g c ih =>
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact mul_mem ih (instr_mem_unitaryGroup g)

lemma circUnitary_instrInv {n : ℕ} (g : Instr n) :
    circUnitary (instrInv g) = (circUnitary [g]).conjTranspose := by
  cases g with
  | h i =>
    simp only [instrInv, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    change embedOp (hadamard.submatrix q1Equiv q1Equiv) (wire1 i) =
      (embedOp (hadamard.submatrix q1Equiv q1Equiv) (wire1 i)).conjTranspose
    rw [← embedOp_conjTranspose, submatrix_equiv_conjTranspose, hadamard_conjTranspose]
  | s i =>
    simp only [instrInv, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    change embedOp (phaseS.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (phaseS.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (phaseS.submatrix q1Equiv q1Equiv) (wire1 i) =
      (embedOp (phaseS.submatrix q1Equiv q1Equiv) (wire1 i)).conjTranspose
    rw [← embedOp_conjTranspose, ← embedOp_mul, ← embedOp_mul,
      submatrix_equiv_conjTranspose, submatrix_equiv_mul, submatrix_equiv_mul, phaseS_cube]
  | t i =>
    simp only [instrInv, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    change embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) *
        embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) =
      (embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i)).conjTranspose
    rw [← embedOp_conjTranspose, ← embedOp_mul, ← embedOp_mul, ← embedOp_mul, ← embedOp_mul,
      ← embedOp_mul, ← embedOp_mul, submatrix_equiv_conjTranspose,
      submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_mul,
      submatrix_equiv_mul, submatrix_equiv_mul, gateT_seven]
  | x i =>
    simp only [instrInv, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    change embedOp (pauliX.submatrix q1Equiv q1Equiv) (wire1 i) =
      (embedOp (pauliX.submatrix q1Equiv q1Equiv) (wire1 i)).conjTranspose
    rw [← embedOp_conjTranspose, submatrix_equiv_conjTranspose, pauliX_conjTranspose]
  | cnot i j hij =>
    simp only [instrInv, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    change embedOp (cnot.submatrix q2Equiv q2Equiv) (wire2 i j hij) =
      (embedOp (cnot.submatrix q2Equiv q2Equiv) (wire2 i j hij)).conjTranspose
    rw [← embedOp_conjTranspose, submatrix_equiv_conjTranspose, cnot_conjTranspose]

lemma circUnitary_circInv {n : ℕ} (c : List (Instr n)) :
    circUnitary (circInv c) = (circUnitary c).conjTranspose := by
  induction c with
  | nil => simp [circInv, circUnitary, Circuit.unitary]
  | cons g c ih =>
    have hinv : circInv (g :: c) = circInv c ++ instrInv g := by
      simp [circInv, List.reverse_cons, List.map_append, List.flatten_append]
    have hcons : circUnitary (g :: c) = circUnitary c * circUnitary [g] := by
      simpa using circUnitary_append [g] c
    rw [hinv, circUnitary_append, ih, circUnitary_instrInv, hcons, Matrix.conjTranspose_mul]

lemma circInv_length_le {n : ℕ} (c : List (Instr n)) :
    (circInv c).length ≤ 7 * c.length := by
  induction c with
  | nil => simp [circInv]
  | cons g c ih =>
    have hinv : circInv (g :: c) = circInv c ++ instrInv g := by
      simp [circInv, List.reverse_cons, List.map_append, List.flatten_append]
    have hlen : (instrInv g).length ≤ 7 := by cases g <;> simp [instrInv]
    rw [hinv, List.length_append, List.length_cons]
    omega

end SCCA

set_option maxHeartbeats 400000
namespace SCCA
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL ShorCleanCompile

/-! ### Vectors -/

lemma act_one' {ι : Type} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  apply WithLp.ofLp_injective; simp [act]

lemma toLp_apply' {ι : Type} (f : ι → ℂ) (i : ι) :
    (WithLp.toLp 2 f : EuclideanSpace ℂ ι) i = f i := rfl

lemma push_apply' {T R : Type} [Fintype T] [Fintype R] (e : T → R) (v : EuclideanSpace ℂ T) (r : R) :
    push e v r = ∑ t, if e t = r then v t else 0 := rfl

lemma push_eq_sum {T R : Type} [Fintype T] [Fintype R] [DecidableEq R] (e : T → R)
    (v : EuclideanSpace ℂ T) : push e v = ∑ t, v t • ket (e t) := by
  apply WithLp.ofLp_injective
  funext r
  rw [ofLp_sum]
  simp only [push, WithLp.ofLp_toLp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : e t = r
  · rw [if_pos h]; subst h; simp [ket_apply]
  · rw [if_neg h]; simp [ket_apply, h]

lemma act_push_perm {T R : Type} [Fintype T] [Fintype R] [DecidableEq R] (M : Matrix R R ℂ)
    (e e' : T → R) (h : ∀ t, act M (ket (e t)) = ket (e' t)) (v : EuclideanSpace ℂ T) :
    act M (push e v) = push e' v := by
  rw [push_eq_sum, push_eq_sum, act_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [act_smul, h]

lemma push_comp_invol {T R : Type} [Fintype T] [Fintype R] (e : T → R) (σ : T → T)
    (hσ : Function.Involutive σ) (v : EuclideanSpace ℂ T) :
    push (fun t => e (σ t)) v = push e (WithLp.toLp 2 (fun t => v (σ t))) := by
  apply WithLp.ofLp_injective
  funext r
  simp only [push, WithLp.ofLp_toLp]
  exact Fintype.sum_equiv (hσ.toPerm σ) _ _ (fun t => by
    simp only [Function.Involutive.coe_toPerm, hσ t, toLp_apply'])

/-! ### Fin.append bookkeeping -/

lemma append_lt {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (i : ℕ) (h : i < m + n)
    (hi : i < m) : Fin.append a b ⟨i, h⟩ = a ⟨i, hi⟩ := by
  have : (⟨i, h⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, hi⟩ := rfl
  rw [this, Fin.append_left]

lemma append_ge {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (i : ℕ) (h : i < m + n)
    (hi : m ≤ i) : Fin.append a b ⟨i, h⟩ = b ⟨i - m, by omega⟩ := by
  have : (⟨i, h⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, by omega⟩ := Fin.ext (by simp; omega)
  rw [this, Fin.append_right]

lemma splitQ_append {a b : ℕ} (u : Qubits a) (v : Qubits b) :
    splitQ a b (Fin.append u v) = (u, v) := (splitQ a b).apply_symm_apply (u, v)

lemma append_inj {a b : ℕ} (u u' : Qubits a) (v v' : Qubits b) :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    have h2 := congrArg (splitQ a b) h
    rw [splitQ_append, splitQ_append] at h2
    exact Prod.mk.inj h2
  · rintro ⟨rfl, rfl⟩; rfl

lemma append_surj {a b : ℕ} (r : Qubits (a + b)) : ∃ u v, r = Fin.append u v :=
  ⟨(splitQ a b r).1, (splitQ a b r).2, ((splitQ a b).symm_apply_apply r).symm⟩

/-- The register layout `input | answer | work`. -/
def bc {X : Type} {m W w : ℕ} (cx : X → Qubits m) (p : X × (Qubits W × Qubits w)) :
    Qubits (m + (W + w)) := Fin.append (cx p.1) (Fin.append p.2.1 p.2.2)

lemma bc_apply {X : Type} {m W w : ℕ} (cx : X → Qubits m) (p : X × (Qubits W × Qubits w))
    (i : ℕ) (h : i < m + (W + w)) :
    bc cx p ⟨i, h⟩ =
      if h1 : i < m then cx p.1 ⟨i, h1⟩
      else if h2 : i - m < W then p.2.1 ⟨i - m, h2⟩ else p.2.2 ⟨i - m - W, by omega⟩ := by
  unfold bc
  by_cases h1 : i < m
  · rw [dif_pos h1, append_lt _ _ _ _ h1]
  · rw [dif_neg h1, append_ge _ _ _ _ (by omega)]
    by_cases h2 : i - m < W
    · rw [dif_pos h2, append_lt _ _ _ _ h2]
    · rw [dif_neg h2, append_ge _ _ _ _ (by omega)]

/-! ### Copy layers -/

/-- Bit `i` of `q`, `false` out of range. -/
def bitAt {n : ℕ} (q : Qubits n) (i : ℕ) : Bool := if h : i < n then q ⟨i, h⟩ else false

/-- Effect of `copyLayer src dst len` on a basis word. -/
def copyF {n : ℕ} (src dst len : ℕ) (q : Qubits n) : Qubits n :=
  fun j => if dst ≤ j.val ∧ j.val < dst + len then xor (q j) (bitAt q (src + (j.val - dst))) else q j

lemma copyLayer_zero {n : ℕ} (src dst : ℕ) : (copyLayer src dst 0 : List (Instr n)) = [] := by
  simp [copyLayer]

lemma copyLayer_succ {n : ℕ} (src dst len : ℕ) :
    (copyLayer src dst (len + 1) : List (Instr n)) =
      copyLayer src dst len ++ cnotAt (src + len) (dst + len) := by
  simp [copyLayer, List.range_succ, List.flatMap_append]

lemma act_copyLayer {n : ℕ} (src dst len : ℕ) (hs : src + len ≤ n) (hd : dst + len ≤ n)
    (hdis : src + len ≤ dst ∨ dst + len ≤ src) (q : Qubits n) :
    act (circUnitary (copyLayer src dst len : List (Instr n))) (ket q) =
      ket (copyF src dst len q) := by
  induction len with
  | zero =>
    have hq : copyF src dst 0 q = q := by
      funext j
      simp only [copyF]
      rw [if_neg (by omega)]
    rw [copyLayer_zero, circUnitary_nil, act_one', hq]
  | succ len ih =>
    rw [copyLayer_succ, circUnitary_append, act_mul, ih (by omega) (by omega) (by omega)]
    have h1 : src + len < n := by omega
    have h2 : dst + len < n := by omega
    have h3 : src + len ≠ dst + len := by omega
    have hc : (cnotAt (src + len) (dst + len) : List (Instr n)) =
        [Instr.cnot ⟨src + len, h1⟩ ⟨dst + len, h2⟩ (fun e => h3 (congrArg Fin.val e))] :=
      dif_pos ⟨h1, h2, h3⟩
    rw [hc, act_cnot_ket]
    congr 1
    funext j
    by_cases hj : j = ⟨dst + len, h2⟩
    · subst hj
      rw [Function.update_self]
      simp only [copyF, bitAt]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        dif_pos (show src + (dst + len - dst) < n by omega)]
      congr 2
      ext; simp
    · rw [Function.update_of_ne hj]
      have hjv : j.val ≠ dst + len := fun h => hj (Fin.ext h)
      simp only [copyF]
      by_cases hcnd : dst ≤ j.val ∧ j.val < dst + len
      · rw [if_pos hcnd, if_pos (by omega)]
      · rw [if_neg hcnd, if_neg (by omega)]

/-- The input copy: XOR the padded input into the work word. -/
def sig1 {X : Type} {m W w : ℕ} (cx : X → Qubits m) (t : X × (Qubits W × Qubits w)) :
    X × (Qubits W × Qubits w) :=
  (t.1, (t.2.1, fun j => xor (t.2.2 j) (padTo w (cx t.1) j)))

/-- The answer copy: XOR the first `W` work bits into the answer word. -/
def sig2 {X : Type} {W w : ℕ} (hW : W ≤ w) (t : X × (Qubits W × Qubits w)) :
    X × (Qubits W × Qubits w) :=
  (t.1, (fun j => xor (t.2.1 j) (readOut hW t.2.2 j), t.2.2))

lemma sig1_invol {X : Type} {m W w : ℕ} (cx : X → Qubits m) :
    Function.Involutive (sig1 (W := W) (w := w) cx) := by
  intro t
  rcases t with ⟨x, a, k⟩
  simp only [sig1]
  congr 1; congr 1
  funext j; simp

lemma sig2_invol {X : Type} {W w : ℕ} (hW : W ≤ w) :
    Function.Involutive (sig2 (X := X) hW) := by
  intro t
  rcases t with ⟨x, a, k⟩
  simp only [sig2]
  congr 1; congr 1
  funext j; simp

lemma copyIn_bc {X : Type} {m W w : ℕ} (cx : X → Qubits m)
    (t : X × (Qubits W × Qubits w)) :
    copyF 0 (m + W) m (bc cx t) = bc cx (sig1 cx t) := by
  funext j
  rcases j with ⟨i, hi⟩
  simp only [copyF]
  rw [bc_apply, bc_apply]
  simp only [sig1]
  by_cases h1 : i < m
  · rw [if_neg (by omega), dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i - m < W
    · rw [if_neg (by omega), dif_pos h2, dif_pos h2]
    · rw [dif_neg h2, dif_neg h2]
      by_cases h3 : i < m + W + m
      · rw [if_pos ⟨by omega, h3⟩]
        simp only [bitAt]
        rw [dif_pos (by omega), bc_apply, dif_pos (show 0 + (i - (m + W)) < m by omega)]
        simp only [padTo]
        rw [dif_pos (show i - m - W < m by omega)]
        congr 2
        exact Fin.ext (by dsimp only; omega)
      · rw [if_neg (by omega)]
        simp only [padTo]
        rw [dif_neg (show ¬ (i - m - W < m) by omega)]
        simp

lemma copyAns_bc {X : Type} {m W w : ℕ} (cx : X → Qubits m) (hW : W ≤ w)
    (t : X × (Qubits W × Qubits w)) :
    copyF (m + W) m W (bc cx t) = bc cx (sig2 hW t) := by
  funext j
  rcases j with ⟨i, hi⟩
  simp only [copyF]
  rw [bc_apply, bc_apply]
  simp only [sig2]
  by_cases h1 : i < m
  · rw [if_neg (by omega), dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i - m < W
    · rw [if_pos ⟨by omega, by omega⟩, dif_pos h2, dif_pos h2]
      simp only [bitAt]
      rw [dif_pos (by omega), bc_apply, dif_neg (by omega), dif_neg (by omega)]
      simp only [readOut]
      have hidx : (⟨m + W + (i - m) - m - W, by omega⟩ : Fin w) = Fin.castLE hW ⟨i - m, h2⟩ :=
        Fin.ext (by simp only [Fin.val_castLE]; omega)
      rw [hidx]
    · rw [if_neg (by omega), dif_neg h2, dif_neg h2]

/-! ### Work stages -/

lemma circUnitary_onWork {m W w : ℕ} (c : List (Instr w)) :
    circUnitary (onWork (m := m) (W := W) c) =
      liftLeft m (W + w) (liftLeft W w (circUnitary c)) := by
  rw [onWork, circUnitary_shiftCirc, circUnitary_shiftCirc]

lemma act_lift_ket {X : Type} {m W w : ℕ} (cx : X → Qubits m) (U : Matrix (Qubits w) (Qubits w) ℂ)
    (t : X × (Qubits W × Qubits w)) :
    act (liftLeft m (W + w) (liftLeft W w U)) (ket (bc cx t)) =
      ∑ k', U k' t.2.2 • ket (bc cx (t.1, (t.2.1, k'))) := by
  apply WithLp.ofLp_injective
  funext r
  rw [act_ket, ofLp_sum]
  simp only [WithLp.ofLp_toLp, Finset.sum_apply]
  obtain ⟨r1, r23, rfl⟩ := append_surj r
  obtain ⟨r2, r3, rfl⟩ := append_surj r23
  simp only [liftLeft, Matrix.of_apply, bc, splitQ_append]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, append_inj, smul_eq_mul]
  by_cases h1 : r1 = cx t.1
  · by_cases h2 : r2 = t.2.1
    · rw [if_pos h1, if_pos h2]
      rw [Finset.sum_eq_single r3]
      · simp [h1, h2]
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_pos h1, if_neg h2]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm h2]
  · rw [if_neg h1]
    symm; refine Finset.sum_eq_zero fun k _ => ?_
    simp [Ne.symm h1]

/-- Fiberwise action of `U` on the work word. -/
def fib {X : Type} {W w : ℕ} (U : Matrix (Qubits w) (Qubits w) ℂ)
    (v : EuclideanSpace ℂ (X × (Qubits W × Qubits w))) : EuclideanSpace ℂ (X × (Qubits W × Qubits w)) :=
  WithLp.toLp 2 fun t => ∑ k, U t.2.2 k * v (t.1, (t.2.1, k))

lemma act_lift_push {X : Type} [Fintype X] {m W w : ℕ} (cx : X → Qubits m)
    (U : Matrix (Qubits w) (Qubits w) ℂ) (v : EuclideanSpace ℂ (X × (Qubits W × Qubits w))) :
    act (liftLeft m (W + w) (liftLeft W w U)) (push (bc cx) v) = push (bc cx) (fib U v) := by
  rw [push_eq_sum, push_eq_sum, act_sum]
  simp only [act_smul, act_lift_ket, Finset.smul_sum, smul_smul, fib, toLp_apply', Finset.sum_smul]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [mul_comm]

end SCCA

set_option maxHeartbeats 400000
namespace SCCA
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL ShorCleanCompile

lemma act_apply' {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

lemma symm_eq_act {w : ℕ} (c : List (Instr w))
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w))
    (hu : ∀ v, u v = act (circUnitary c) v) (v : EuclideanSpace ℂ (Qubits w)) :
    u.symm v = act (circUnitary c).conjTranspose v := by
  have hU := circUnitary_mem_unitaryGroup c
  have h1 : star (circUnitary c) * circUnitary c = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose] at h1
  calc u.symm v = act ((circUnitary c).conjTranspose * circUnitary c) (u.symm v) := by rw [h1, act_one']
    _ = act (circUnitary c).conjTranspose (act (circUnitary c) (u.symm v)) := act_mul _ _ _
    _ = act (circUnitary c).conjTranspose (u (u.symm v)) := by rw [hu]
    _ = act (circUnitary c).conjTranspose v := by rw [LinearIsometryEquiv.apply_symm_apply]

lemma xor_eq_zero {n : ℕ} (a b : Qubits n) :
    (fun j => xor (a j) (b j)) = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext j; have := congrFun h j; simpa using this
  · rintro rfl; funext j; simp

lemma pad_eq_bc {X : Type} {m W w : ℕ} (cx : X → Qubits m) (x : X) :
    padTo (m + (W + w)) (cx x) = bc cx (x, ((fun _ => false), (fun _ => false))) := by
  funext j
  rcases j with ⟨i, hi⟩
  rw [bc_apply]
  simp only [padTo]
  by_cases h1 : i < m
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    split_ifs <;> rfl

/-- The padded input `|x⟩|0⟩|0⟩` weighted by `ψ`. -/
def vin {X : Type} {W w : ℕ} (ψ : EuclideanSpace ℂ X) : EuclideanSpace ℂ (X × (Qubits W × Qubits w)) :=
  WithLp.toLp 2 fun t => if t.2.1 = (fun _ => false) ∧ t.2.2 = (fun _ => false) then ψ t.1 else 0

lemma vin_apply {X : Type} {W w : ℕ} (ψ : EuclideanSpace ℂ X) (t : X × (Qubits W × Qubits w)) :
    vin ψ t = if t.2.1 = (fun _ => false) ∧ t.2.2 = (fun _ => false) then ψ t.1 else 0 := rfl

theorem action {X : Type} [Fintype X] {m W w : ℕ} (cx : X → Qubits m) (c : List (Instr w))
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w))
    (hm : m ≤ w) (hW : W ≤ w) (hu : ∀ v, u v = act (circUnitary c) v)
    (ψ : EuclideanSpace ℂ X) :
    act (circUnitary (cleanCircuit m W c)) (embedVec (fun x => padTo (m + (W + w)) (cx x)) ψ) =
      push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ
        (fun x => clean u (readOut hW) (padTo w (cx x)))) := by
  -- initial state
  have h0 : embedVec (fun x => padTo (m + (W + w)) (cx x)) ψ = push (bc cx) (vin ψ) := by
    apply WithLp.ofLp_injective
    funext r
    simp only [embedVec, push, WithLp.ofLp_toLp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · rw [pad_eq_bc]
        by_cases h : bc cx (x, ((fun _ => false), (fun _ => false))) = r
        · rw [if_pos h, if_pos h, vin_apply, if_pos ⟨rfl, rfl⟩]
        · rw [if_neg h, if_neg h]
      · intro k _ hk
        by_cases h : bc cx (x, ((fun _ => false), k)) = r
        · rw [if_pos h, vin_apply, if_neg (fun hc => hk hc.2)]
        · rw [if_neg h]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · intro a _ ha
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : bc cx (x, (a, k)) = r
      · rw [if_pos h, vin_apply, if_neg (fun hc => ha hc.1)]
      · rw [if_neg h]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  -- the two copy stages
  have hA : ∀ v, act (circUnitary (copyLayer 0 (m + W) m : List (Instr (m + (W + w)))))
      (push (bc cx) v) = push (fun t => bc cx (sig1 cx t)) v := fun v =>
    act_push_perm _ _ _ (fun t => by
      rw [act_copyLayer 0 (m + W) m (by omega) (by omega) (by omega), copyIn_bc cx]) v
  have hC : ∀ v, act (circUnitary (copyLayer (m + W) m W : List (Instr (m + (W + w)))))
      (push (bc cx) v) = push (fun t => bc cx (sig2 hW t)) v := fun v =>
    act_push_perm _ _ _ (fun t => by
      rw [act_copyLayer (m + W) m W (by omega) (by omega) (by omega), copyAns_bc cx hW]) v
  have hnat : (fun t => bc cx (sig1 cx t)) = nativeCode (W := W) (w := w) cx := by
    funext t; rfl
  -- assemble
  rw [cleanCircuit, circUnitary_append, circUnitary_append, circUnitary_append, circUnitary_append,
    act_mul, act_mul, act_mul, act_mul, h0, hA, push_comp_invol _ _ (sig1_invol cx),
    circUnitary_onWork (c := c), act_lift_push, hC, push_comp_invol _ _ (sig2_invol hW),
    circUnitary_onWork (c := circInv c), circUnitary_circInv, act_lift_push, hA, hnat]
  congr 1
  -- entrywise identification
  apply WithLp.ofLp_injective
  funext t
  rcases t with ⟨x, a, k⟩
  have key : ∀ (a' : Qubits W) (k' : Qubits w),
      (∑ k'', circUnitary c k' k'' * (if a' = (fun _ => false) ∧
        (fun j => xor (k'' j) (padTo w (cx x) j)) = (fun _ => false) then ψ x else 0)) =
      if a' = (fun _ => false) then circUnitary c k' (padTo w (cx x)) * ψ x else 0 := by
    intro a' k'
    by_cases ha : a' = (fun _ => false)
    · rw [if_pos ha, Finset.sum_eq_single (padTo w (cx x))]
      · rw [if_pos ⟨ha, (xor_eq_zero _ _).mpr rfl⟩]
      · intro k'' _ hk
        rw [if_neg (fun hc => hk ((xor_eq_zero k'' _).mp hc.2)), mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun k'' _ => ?_
      rw [if_neg (fun hc => ha hc.1), mul_zero]
  simp only [WithLp.ofLp_toLp, fib, toLp_apply', sig1, sig2, vin_apply]
  simp only [key]
  simp only [ShorCleanSemanticsRL.controlled, clean, liftUnitary, WithLp.ofLp_toLp]
  rw [symm_eq_act c u hu, act_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [fiber, graph, toLp_apply', ShorCleanSemanticsRL.basis, hu, act_ket]
  by_cases hr : a = readOut hW k'
  · rw [if_pos ((xor_eq_zero a (readOut hW k')).mpr hr), if_pos hr]
    ring
  · rw [if_neg (fun hc => hr ((xor_eq_zero a (readOut hW k')).mp hc)), if_neg hr]
    ring

end SCCA

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem solution
    {X : Type} [Fintype X] {m W w : ℕ} (cx : X→Qubits m) (c : List (Instr w))
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w))
    (hm : m ≤ w) (hW : W ≤ w) (hu : ∀ v,u v=act (circUnitary c) v)
    (ψ : EuclideanSpace ℂ X) :
    act (circUnitary (ShorCleanCompile.cleanCircuit m W c))
        (embedVec (fun x=>padTo (m+(W+w)) (cx x)) ψ)=
      push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ
        (fun x=>clean u (readOut hW) (padTo w (cx x)))) :=
  SCCA.action cx c u hm hW hu ψ
