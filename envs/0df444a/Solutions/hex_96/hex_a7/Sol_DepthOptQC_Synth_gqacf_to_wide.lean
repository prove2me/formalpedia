-- Prove2me | solution 1 for DepthOptQC.Synth.gqacf_to_wide
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:37:29.523606+00:00
-- url     : https://prove2.me/submissions/c3085cf4-72f6-4bf0-8770-1c41f2a7d577

import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_70.hex_69.Def_DepthOptQC_Synth_gqacfGateSet
import Definitions.hex_06.hex_18.Def_DepthOptQC_Synth_wideGateSet

open DepthOptQC.Synth
open QAlgorithms

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace CW

open Matrix
open scoped Kronecker

/-! ## Embedded operators -/

noncomputable def splitEquiv {k n : ℕ} (w : Fin k ↪ Fin n) :
    Qubits n ≃ Qubits k × ({i : Fin n // i ∉ Set.range w} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range w) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective w w.injective).symm (Equiv.refl Bool))
      (Equiv.refl _))

theorem splitEquiv_fst {k n : ℕ} (w : Fin k ↪ Fin n) (z : Qubits n) :
    (splitEquiv w z).1 = z ∘ w := by
  funext j
  simp [splitEquiv, Equiv.arrowCongr_apply, Equiv.piEquivPiSubtypeProd]

theorem splitEquiv_snd {k n : ℕ} (w : Fin k ↪ Fin n) (z : Qubits n) :
    (splitEquiv w z).2 = fun i => z i.1 := by
  funext j
  simp [splitEquiv, Equiv.piEquivPiSubtypeProd]

theorem embedOp_eq {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w = (M ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ Set.range w} → Bool)
      ({i : Fin n // i ∉ Set.range w} → Bool) ℂ)).submatrix (splitEquiv w) (splitEquiv w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, splitEquiv_fst,
    splitEquiv_snd, Matrix.one_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos, mul_one]
    funext i; exact h i.1 i.2
  · rw [if_neg h, if_neg, mul_zero]
    intro h'; apply h; intro a ha; exact congrFun h' ⟨a, ha⟩

theorem embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w * embedOp B w = embedOp (A * B) w := by
  rw [embedOp_eq, embedOp_eq, embedOp_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (u : Fin k ↪ Fin m)
    (w : Fin m ↪ Fin n) : embedOp M (u.trans w) = embedOp (embedOp M u) w := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hc : (∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a) ↔
      ((∀ a : Fin n, a ∉ Set.range w → y a = z a) ∧
        ∀ b : Fin m, b ∉ Set.range u → (y ∘ w) b = (z ∘ w) b) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun b hb => h (w b) ?_⟩
      · rintro ⟨i, rfl⟩; exact ha ⟨u i, rfl⟩
      · rintro ⟨i, hi⟩; apply hb; refine ⟨i, ?_⟩
        simp only [Function.Embedding.trans_apply] at hi; exact w.injective hi
    · rintro ⟨h1, h2⟩ a ha
      by_cases haw : a ∈ Set.range w
      · obtain ⟨b, rfl⟩ := haw
        apply h2 b
        rintro ⟨i, rfl⟩; exact ha ⟨i, rfl⟩
      · exact h1 a haw
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range u → (y ∘ w) b = (z ∘ w) b
    · rw [if_pos (hc.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun h => h2 (hc.1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (hc.1 h).1), if_neg h1]

open Classical in
theorem embedOp_mul_apply_disj {k l n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ)
    (B : Matrix (Qubits l) (Qubits l) ℂ) (w : Fin k ↪ Fin n) (w' : Fin l ↪ Fin n)
    (hd : Disjoint (Set.range w) (Set.range w')) (y z : Qubits n) :
    (embedOp A w * embedOp B w') y z =
      if (∀ a, a ∉ Set.range w → a ∉ Set.range w' → y a = z a) then
        A (y ∘ w) (z ∘ w) * B (y ∘ w') (z ∘ w') else 0 := by
  rw [Matrix.mul_apply]
  set xs : Qubits n := fun a => if a ∈ Set.range w then z a else y a with hxs
  have xs_pos : ∀ a, a ∈ Set.range w → xs a = z a := fun a h => by
    show (if a ∈ Set.range w then z a else y a) = z a; rw [if_pos h]
  have xs_neg : ∀ a, a ∉ Set.range w → xs a = y a := fun a h => by
    show (if a ∈ Set.range w then z a else y a) = y a; rw [if_neg h]
  have hxw : xs ∘ w = z ∘ w := by
    funext b; exact xs_pos (w b) ⟨b, rfl⟩
  have hxw' : xs ∘ w' = y ∘ w' := by
    funext b
    have : w' b ∉ Set.range w := fun h => Set.disjoint_left.mp hd h ⟨b, rfl⟩
    exact xs_neg _ this
  rw [Finset.sum_eq_single xs]
  · simp only [embedOp, Matrix.of_apply, hxw, hxw']
    have c1 : ∀ a, a ∉ Set.range w → y a = xs a := fun a ha => (xs_neg a ha).symm
    rw [if_pos c1]
    by_cases hc : ∀ a, a ∉ Set.range w → a ∉ Set.range w' → y a = z a
    · rw [if_pos hc, if_pos]
      intro a ha
      by_cases haw : a ∈ Set.range w
      · exact xs_pos a haw
      · rw [xs_neg a haw]; exact hc a haw ha
    · rw [if_neg hc, if_neg, mul_zero]
      intro h; apply hc; intro a ha ha'
      have := h a ha'
      rw [xs_neg a ha] at this; exact this
  · intro x _ hx
    simp only [embedOp, Matrix.of_apply]
    by_cases h1 : ∀ a, a ∉ Set.range w → y a = x a
    · by_cases h2 : ∀ a, a ∉ Set.range w' → x a = z a
      · exfalso; apply hx; funext a
        by_cases haw : a ∈ Set.range w
        · have : a ∉ Set.range w' := fun h => Set.disjoint_left.mp hd haw h
          rw [xs_pos a haw, h2 a this]
        · rw [xs_neg a haw, h1 a haw]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · simp

theorem embedOp_commute {k l n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ)
    (B : Matrix (Qubits l) (Qubits l) ℂ) (w : Fin k ↪ Fin n) (w' : Fin l ↪ Fin n)
    (hd : Disjoint (Set.range w) (Set.range w')) :
    Commute (embedOp A w) (embedOp B w') := by
  show embedOp A w * embedOp B w' = embedOp B w' * embedOp A w
  ext y z
  rw [embedOp_mul_apply_disj A B w w' hd, embedOp_mul_apply_disj B A w' w hd.symm]
  by_cases hc : ∀ a, a ∉ Set.range w → a ∉ Set.range w' → y a = z a
  · rw [if_pos hc, if_pos (fun a h1 h2 => hc a h2 h1), mul_comm]
  · rw [if_neg hc, if_neg (fun h => hc fun a h1 h2 => h a h2 h1)]

/-! ## Gate identities -/

theorem r2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast; ring

theorem id_X : pauliX = QAlgorithms.hadamard * phaseS * phaseS * QAlgorithms.hadamard := by
  have hr := r2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  cases i <;> cases j <;>
    simp [pauliX, QAlgorithms.hadamard, phaseS, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply]
  all_goals first
    | linear_combination (-(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * hI
    | linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hI
    | linear_combination (-2 : ℂ) * hr + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hI
    | linear_combination (2 : ℂ) * hr - (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hI
    | linear_combination (2 : ℂ) * hr + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hI
    | linear_combination (-2 : ℂ) * hr - (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hI

theorem id_Z : pauliZ = phaseS * phaseS := by
  ext i j
  cases i <;> cases j <;> simp [pauliZ, phaseS, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply]

theorem id_Sdg : phaseSdg = phaseS * phaseS * phaseS := by
  ext i j
  cases i <;> cases j <;> simp [phaseSdg, phaseS, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply]

theorem id_CZ : cz = ((1 : Matrix Bool Bool ℂ) ⊗ₖ QAlgorithms.hadamard) * cnot *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ QAlgorithms.hadamard) := by
  have hr := r2
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cz, cnot, QAlgorithms.hadamard, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.diagonal_apply, kroneckerMap_apply, Matrix.one_apply]
  all_goals first
    | linear_combination (-2 : ℂ) * hr
    | linear_combination (2 : ℂ) * hr

/-! ## Gate matrices on qubit registers -/

def e1 : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun x := fun _ => x
  left_inv b := by funext i; fin_cases i; rfl
  right_inv x := rfl

def e2 : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- one-qubit matrices on `Qubits 1` -/
noncomputable def m1 (M : Matrix Bool Bool ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ := M.submatrix e1 e1

theorem m1_mul (A B : Matrix Bool Bool ℂ) : m1 (A * B) = m1 A * m1 B :=
  (Matrix.submatrix_mul_equiv A B e1 e1 e1).symm

theorem embedOp_ofMatrix1 {n : ℕ} (M : Matrix Bool Bool ℂ) (w : Fin 1 ↪ Fin n) :
    embedOp (Gate.ofMatrix1 M).mat w = embedOp (m1 M) w := rfl

/-- two-qubit matrices on `Qubits 2` -/
noncomputable def m2 (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix (Qubits 2) (Qubits 2) ℂ :=
  M.submatrix e2 e2

theorem m2_mul (A B : Matrix (Bool × Bool) (Bool × Bool) ℂ) : m2 (A * B) = m2 A * m2 B :=
  (Matrix.submatrix_mul_equiv A B e2 e2 e2).symm

theorem embedOp_ofMatrix2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (w : Fin 2 ↪ Fin n) :
    embedOp (Gate.ofMatrix2 M).mat w = embedOp (m2 M) w := rfl

def u1 : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩

theorem embedOp_H_u1 :
    embedOp (m1 QAlgorithms.hadamard) u1 = m2 ((1 : Matrix Bool Bool ℂ) ⊗ₖ QAlgorithms.hadamard) := by
  ext y z
  have hc : (∀ a : Fin 2, a ∉ Set.range u1 → y a = z a) ↔ y 0 = z 0 := by
    constructor
    · intro h; apply h; rintro ⟨i, hi⟩
      have h10 : (1 : Fin 2) = 0 := hi
      exact absurd h10 (by decide)
    · intro h a ha
      fin_cases a
      · exact h
      · exact absurd ⟨0, rfl⟩ ha
  show (if ∀ a : Fin 2, a ∉ Set.range u1 → y a = z a then
      QAlgorithms.hadamard (y (u1 0)) (z (u1 0)) else 0) =
    (if y 0 = z 0 then 1 else 0) * QAlgorithms.hadamard (y 1) (z 1)
  rw [if_congr hc rfl rfl]
  by_cases h : y 0 = z 0
  · rw [if_pos h, if_pos h, one_mul]; rfl
  · rw [if_neg h, if_neg h, zero_mul]

theorem fanOut1_eq : (fanOutMat 1 : Matrix (Qubits 2) (Qubits 2) ℂ) = m2 cnot := by
  ext y z
  show (if y = (fun j : Fin 2 => if j = 0 then z 0 else xor (z j) (z 0)) then (1 : ℂ) else 0) =
    (if y 0 = z 0 ∧ y 1 = xor (z 1) (z 0) then 1 else 0)
  congr 1
  apply propext
  rw [funext_iff, Fin.forall_fin_two]
  simp

theorem gToffoli1_eq : (gToffoliMat 1 : Matrix (Qubits 2) (Qubits 2) ℂ) = m2 cnot := by
  ext y z
  show (if y = Function.update z (Fin.last 1)
      (xor (z (Fin.last 1)) (decide (∀ i : Fin 1, z i.castSucc = true))) then (1 : ℂ) else 0) =
    (if y 0 = z 0 ∧ y 1 = xor (z 1) (z 0) then 1 else 0)
  congr 1
  apply propext
  rw [funext_iff, Fin.forall_fin_two]
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  rw [h1]
  simp [Function.update_apply, h0]

/-! ## Circuits -/

theorem cu_nil {S : Set Gate} {n : ℕ} : Circuit.unitary ([] : Circuit S n) = 1 := rfl

theorem cu_cons {S : Set Gate} {n : ℕ} (a : GateApp S n) (l : Circuit S n) :
    Circuit.unitary (a :: l) = Circuit.unitary l * embedOp a.gate.mat a.wires := by
  simp [Circuit.unitary, List.reverse_cons, List.prod_append]

theorem cu_append {S : Set Gate} {n : ℕ} (l₁ l₂ : Circuit S n) :
    Circuit.unitary (l₁ ++ l₂) = Circuit.unitary l₂ * Circuit.unitary l₁ := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

section compile

variable {n wF wT : ℕ}

theorem memH : Gate.ofMatrix1 QAlgorithms.hadamard ∈ wideGateSet wF wT :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _))

theorem memS : Gate.ofMatrix1 phaseS ∈ wideGateSet wF wT :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl))

theorem memF (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ wF) : fanOut k ∈ wideGateSet wF wT :=
  Set.mem_union_left _ (Set.mem_union_right _ ⟨k, h1, h2, rfl⟩)

theorem memT (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ wT) : gToffoli k ∈ wideGateSet wF wT :=
  Set.mem_union_right _ ⟨k, h1, h2, rfl⟩

noncomputable def hA (w : Fin 1 ↪ Fin n) : GateApp (wideGateSet wF wT) n :=
  ⟨Gate.ofMatrix1 QAlgorithms.hadamard, memH, w⟩

noncomputable def sA (w : Fin 1 ↪ Fin n) : GateApp (wideGateSet wF wT) n :=
  ⟨Gate.ofMatrix1 phaseS, memS, w⟩

/-- a CNOT from the target gate set: a Fan-Out with one target or a Toffoli with one control -/
theorem exists_cnot (hw : 1 ≤ wF ∨ 1 ≤ wT) (w : Fin 2 ↪ Fin n) :
    ∃ a : GateApp (wideGateSet wF wT) n, Set.range a.wires = Set.range w ∧
      embedOp a.gate.mat a.wires = embedOp (m2 cnot) w := by
  rcases hw with hF | hT
  · refine ⟨⟨fanOut 1, memF 1 le_rfl hF, w⟩, rfl, ?_⟩
    show embedOp (fanOutMat 1 : Matrix (Qubits 2) (Qubits 2) ℂ) w = _
    rw [fanOut1_eq]
  · refine ⟨⟨gToffoli 1, memT 1 le_rfl hT, w⟩, rfl, ?_⟩
    show embedOp (gToffoliMat 1 : Matrix (Qubits 2) (Qubits 2) ℂ) w = _
    rw [gToffoli1_eq]

theorem E_hA (w : Fin 1 ↪ Fin n) :
    embedOp (hA (wF := wF) (wT := wT) w).gate.mat (hA (wF := wF) (wT := wT) w).wires =
      embedOp (m1 QAlgorithms.hadamard) w := rfl

theorem E_sA (w : Fin 1 ↪ Fin n) :
    embedOp (sA (wF := wF) (wT := wT) w).gate.mat (sA (wF := wF) (wT := wT) w).wires =
      embedOp (m1 phaseS) w := rfl

theorem compile_gate (hw : 1 ≤ wF ∨ 1 ≤ wT) (g : GateApp (gqacfGateSet wF wT) n) :
    ∃ cs : Fin 4 → List (GateApp (wideGateSet wF wT) n),
      (∀ j, (cs j).length ≤ 1) ∧
      (∀ j, ∀ a ∈ cs j, Set.range a.wires ⊆ Set.range g.wires) ∧
      Circuit.unitary (cs 0 ++ cs 1 ++ cs 2 ++ cs 3) = embedOp g.gate.mat g.wires := by
  obtain ⟨gate, mem, wires⟩ := g
  simp only [gqacfGateSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq] at mem
  rcases mem with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, hk1, hk2, rfl⟩) |
    ⟨k, hk1, hk2, rfl⟩
  · -- H
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 QAlgorithms.hadamard).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨![[hA w], [], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [hA (wF := wF) (wT := wT) w] = embedOp (m1 QAlgorithms.hadamard) w
      rw [cu_cons, cu_nil, Matrix.one_mul, E_hA]
  · -- X = H S S H
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 pauliX).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨![[hA w], [sA w], [sA w], [hA w]], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [hA (wF := wF) (wT := wT) w, sA w, sA w, hA w] =
        embedOp (m1 pauliX) w
      rw [cu_cons, cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_hA, E_sA, embedOp_mul,
        embedOp_mul, embedOp_mul, ← m1_mul, ← m1_mul, ← m1_mul, ← id_X]
  · -- Z = S S
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 pauliZ).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨![[sA w], [sA w], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [sA (wF := wF) (wT := wT) w, sA w] = embedOp (m1 pauliZ) w
      rw [cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_sA, embedOp_mul, ← m1_mul, ← id_Z]
  · -- S
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 phaseS).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨![[sA w], [], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [sA (wF := wF) (wT := wT) w] = embedOp (m1 phaseS) w
      rw [cu_cons, cu_nil, Matrix.one_mul, E_sA]
  · -- S† = S S S
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 phaseSdg).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨![[sA w], [sA w], [sA w], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [sA (wF := wF) (wT := wT) w, sA w, sA w] =
        embedOp (m1 phaseSdg) w
      rw [cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_sA, embedOp_mul, embedOp_mul,
        ← m1_mul, ← m1_mul, ← id_Sdg]
  · -- CNOT
    obtain ⟨w, rfl⟩ : ∃ w : Fin 2 ↪ Fin n,
        (w : Fin (Gate.ofMatrix2 cnot).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    obtain ⟨cn, hcr, hcE⟩ := exists_cnot hw w
    refine ⟨![[cn], [], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha
      rw [hcr]; exact le_rfl
    · show Circuit.unitary [cn] = embedOp (m2 cnot) w
      rw [cu_cons, cu_nil, Matrix.one_mul, hcE]
  · -- CZ = (I ⊗ H) CNOT (I ⊗ H)
    obtain ⟨w, rfl⟩ : ∃ w : Fin 2 ↪ Fin n,
        (w : Fin (Gate.ofMatrix2 cz).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    obtain ⟨cn, hcr, hcE⟩ := exists_cnot hw w
    refine ⟨![[hA (u1.trans w)], [cn], [hA (u1.trans w)], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha
      · rintro _ ⟨i, rfl⟩; exact ⟨u1 i, rfl⟩
      · rw [hcr]; exact le_rfl
      · rintro _ ⟨i, rfl⟩; exact ⟨u1 i, rfl⟩
    · show Circuit.unitary [hA (wF := wF) (wT := wT) (u1.trans w), cn, hA (u1.trans w)] =
        embedOp (m2 cz) w
      rw [cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_hA, hcE, embedOp_trans, embedOp_H_u1,
        embedOp_mul, embedOp_mul, ← m2_mul, ← m2_mul, ← id_CZ]
  · -- Fan-Out
    refine ⟨![[⟨fanOut k, memF k hk1 hk2, wires⟩], [], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [(⟨fanOut k, memF k hk1 hk2, wires⟩ : GateApp (wideGateSet wF wT) n)] = _
      rw [cu_cons, cu_nil, Matrix.one_mul]
  · -- generalized Toffoli
    refine ⟨![[⟨gToffoli k, memT k hk1 hk2, wires⟩], [], [], []], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j a ha; fin_cases j <;> simp at ha <;> subst ha <;> exact le_rfl
    · show Circuit.unitary [(⟨gToffoli k, memT k hk1 hk2, wires⟩ : GateApp (wideGateSet wF wT) n)] = _
      rw [cu_cons, cu_nil, Matrix.one_mul]

end compile

/-! ## Compiling layer by layer -/

section layering

variable {S T : Set Gate} {n : ℕ}

theorem pairwise_of_length_le_one {α : Type} (R : α → α → Prop) (l : List α) (h : l.length ≤ 1) :
    l.Pairwise R := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [a], _ => exact List.pairwise_singleton R a
  | _ :: _ :: _, h => simp at h

theorem commute_circuits (l₁ l₂ : Circuit T n)
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, Disjoint (Set.range a.wires) (Set.range b.wires)) :
    Commute (Circuit.unitary l₁) (Circuit.unitary l₂) := by
  unfold Circuit.unitary
  apply Commute.list_prod_left
  intro x hx
  apply Commute.list_prod_right
  intro y hy
  simp only [List.mem_reverse, List.mem_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact embedOp_commute _ _ _ _ (h a ha b hb)

theorem rearr {M : Type} [Monoid M] (X Y : Fin 4 → M) (h : ∀ i j, Commute (Y i) (X j)) :
    X 3 * Y 3 * (X 2 * Y 2) * (X 1 * Y 1) * (X 0 * Y 0) =
      X 3 * X 2 * X 1 * X 0 * (Y 3 * (Y 2 * (Y 1 * Y 0))) := by
  have c32 := (h 3 2).eq
  have c31 := (h 3 1).eq
  have c30 := (h 3 0).eq
  have c21 := (h 2 1).eq
  have c20 := (h 2 0).eq
  have c10 := (h 1 0).eq
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc (Y 3) (X 2), c32, mul_assoc]
  congr 1
  rw [← mul_assoc (Y 2) (X 1), c21, mul_assoc, ← mul_assoc (Y 3) (X 1), c31, mul_assoc]
  congr 1
  rw [← mul_assoc (Y 1) (X 0), c10, mul_assoc, ← mul_assoc (Y 2) (X 0), c20, mul_assoc,
    ← mul_assoc (Y 3) (X 0), c30, mul_assoc]

variable (comp : GateApp S n → Fin 4 → List (GateApp T n))

def subL (gs : Circuit S n) (j : Fin 4) : Circuit T n := (gs.map (fun g => comp g j)).flatten

theorem subL_nil (j : Fin 4) : subL comp [] j = [] := rfl

theorem subL_cons (g : GateApp S n) (gs : Circuit S n) (j : Fin 4) :
    subL comp (g :: gs) j = comp g j ++ subL comp gs j := by
  simp [subL]

theorem subL_range (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires) (gs : Circuit S n) (j : Fin 4) (b : GateApp T n) (hb : b ∈ subL comp gs j) :
    ∃ h ∈ gs, Set.range b.wires ⊆ Set.range h.wires := by
  simp only [subL, List.mem_flatten, List.mem_map] at hb
  obtain ⟨l, ⟨h, hh, rfl⟩, hbl⟩ := hb
  exact ⟨h, hh, hran h j b hbl⟩

theorem subL_pairwise (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires) (gs : Circuit S n)
    (hgs : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) (j : Fin 4) :
    (subL comp gs j).Pairwise (fun a b => Disjoint (Set.range a.wires) (Set.range b.wires)) := by
  induction gs with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    rw [subL_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hgs
    refine ⟨pairwise_of_length_le_one _ _ (hlen g j), ih hgs.2, ?_⟩
    intro a ha b hb
    obtain ⟨h, hh, hbh⟩ := subL_range comp hran gs j b hb
    exact Disjoint.mono (hran g j a ha) hbh (hgs.1 h hh)

def blockL (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires) (L : Layer S n) : LayeredCircuit T n :=
  [⟨subL comp L.gates 0, subL_pairwise comp hlen hran L.gates L.disjoint 0⟩,
   ⟨subL comp L.gates 1, subL_pairwise comp hlen hran L.gates L.disjoint 1⟩,
   ⟨subL comp L.gates 2, subL_pairwise comp hlen hran L.gates L.disjoint 2⟩,
   ⟨subL comp L.gates 3, subL_pairwise comp hlen hran L.gates L.disjoint 3⟩]

theorem interleave (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (comp g 0 ++ comp g 1 ++ comp g 2 ++ comp g 3) =
      embedOp g.gate.mat g.wires)
    (gs : Circuit S n)
    (hgs : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) :
    Circuit.unitary (subL comp gs 3) * Circuit.unitary (subL comp gs 2) *
      Circuit.unitary (subL comp gs 1) * Circuit.unitary (subL comp gs 0) = Circuit.unitary gs := by
  induction gs with
  | nil => simp [subL_nil, cu_nil]
  | cons g gs ih =>
    rw [List.pairwise_cons] at hgs
    simp only [subL_cons, cu_append]
    have hY : Circuit.unitary (comp g 3) * (Circuit.unitary (comp g 2) *
        (Circuit.unitary (comp g 1) * Circuit.unitary (comp g 0))) = embedOp g.gate.mat g.wires := by
      rw [← huni g, cu_append, cu_append, cu_append]
    have hc : ∀ i j : Fin 4, Commute (Circuit.unitary (comp g i)) (Circuit.unitary (subL comp gs j)) := by
      intro i j
      apply commute_circuits
      intro a ha b hb
      obtain ⟨h, hh, hbh⟩ := subL_range comp hran gs j b hb
      exact Disjoint.mono (hran g i a ha) hbh (hgs.1 h hh)
    have := rearr (fun j => Circuit.unitary (subL comp gs j)) (fun j => Circuit.unitary (comp g j)) hc
    rw [this, ih hgs.2, hY, cu_cons]

theorem lc_unitary_cons (L : Layer T n) (c : LayeredCircuit T n) :
    LayeredCircuit.unitary (L :: c) = LayeredCircuit.unitary c * Circuit.unitary L.gates := by
  simp only [LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_cons, List.flatten_cons, cu_append]

theorem lc_unitary_cons' (L : Layer S n) (c : LayeredCircuit S n) :
    LayeredCircuit.unitary (L :: c) = LayeredCircuit.unitary c * Circuit.unitary L.gates := by
  simp only [LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_cons, List.flatten_cons, cu_append]

theorem lc_unitary_append' (c₁ c₂ : LayeredCircuit T n) :
    LayeredCircuit.unitary (c₁ ++ c₂) = LayeredCircuit.unitary c₂ * LayeredCircuit.unitary c₁ := by
  simp only [LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_append, List.flatten_append,
    cu_append]

theorem blockL_unitary (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (comp g 0 ++ comp g 1 ++ comp g 2 ++ comp g 3) =
      embedOp g.gate.mat g.wires) (L : Layer S n) :
    LayeredCircuit.unitary (blockL comp hlen hran L) = Circuit.unitary L.gates := by
  rw [← interleave comp hran huni L.gates L.disjoint]
  simp only [blockL, LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, cu_append]

theorem compiled_unitary (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (comp g 0 ++ comp g 1 ++ comp g 2 ++ comp g 3) =
      embedOp g.gate.mat g.wires) (c : LayeredCircuit S n) :
    LayeredCircuit.unitary (c.flatMap (blockL comp hlen hran)) = LayeredCircuit.unitary c := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [List.flatMap_cons, lc_unitary_append', ih, blockL_unitary comp hlen hran huni, lc_unitary_cons']

theorem compiled_depth (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires) (c : LayeredCircuit S n) :
    LayeredCircuit.depth (c.flatMap (blockL comp hlen hran)) = 4 * LayeredCircuit.depth c := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    simp only [LayeredCircuit.depth] at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih]
    simp [blockL]; ring

theorem subL_length (hlen : ∀ g j, (comp g j).length ≤ 1) (gs : Circuit S n) (j : Fin 4) : (subL comp gs j).length ≤ gs.length := by
  induction gs with
  | nil => simp [subL_nil]
  | cons g gs ih =>
    rw [subL_cons, List.length_append, List.length_cons]
    have := hlen g j
    omega

theorem compiled_size (hlen : ∀ g j, (comp g j).length ≤ 1) (hran : ∀ g j, ∀ a ∈ comp g j, Set.range a.wires ⊆ Set.range g.wires) (c : LayeredCircuit S n) :
    LayeredCircuit.size (c.flatMap (blockL comp hlen hran)) ≤ 4 * LayeredCircuit.size c := by
  induction c with
  | nil => simp [LayeredCircuit.size]
  | cons L c ih =>
    simp only [LayeredCircuit.size] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have h0 := subL_length comp hlen L.gates 0
    have h1 := subL_length comp hlen L.gates 1
    have h2 := subL_length comp hlen L.gates 2
    have h3 := subL_length comp hlen L.gates 3
    simp only [blockL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

end layering

end CW

open CW in
/-- **Exact compilation of `G_QACf` into `{H, S}` with Fan-Out and generalized Toffoli**
(Vasconcelos, *Depth-Optimal Quantum Compilation*, arXiv:2609.34659, Theorem 1, p.6; §1.1, p.5). -/
theorem solution :
    ∃ C : ℕ, ∀ (n wF wT : ℕ), (1 ≤ wF ∨ 1 ≤ wT) → ∀ c : LayeredCircuit (gqacfGateSet wF wT) n,
      ∃ c' : LayeredCircuit (wideGateSet wF wT) n,
        c'.unitary = c.unitary ∧ c'.depth ≤ C * c.depth ∧ c'.size ≤ C * c.size := by
  refine ⟨4, fun n wF wT hw c => ?_⟩
  choose comp hlen hran huni using fun g => CW.compile_gate (n := n) hw g
  refine ⟨c.flatMap (blockL comp hlen hran), compiled_unitary comp hlen hran huni c, ?_,
    compiled_size comp hlen hran c⟩
  rw [compiled_depth]
