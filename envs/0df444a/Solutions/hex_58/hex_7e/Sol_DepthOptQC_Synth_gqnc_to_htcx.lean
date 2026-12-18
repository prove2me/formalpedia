-- Prove2me | solution 1 for DepthOptQC.Synth.gqnc_to_htcx
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:47:20.622199+00:00
-- url     : https://prove2.me/submissions/bacf83ad-4632-47dd-9215-98e050d56ee1

import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_56.hex_d8.Def_DepthOptQC_Synth_gqncGateSet
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Theorems.hex_c4.hex_b5.Thm_ConstOverheadCompile_Main_Supplement_reversible_to_cliffordT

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

/-! ## Circuits -/

theorem cu_nil {S : Set Gate} {n : ℕ} : Circuit.unitary ([] : Circuit S n) = 1 := rfl

theorem cu_cons {S : Set Gate} {n : ℕ} (a : GateApp S n) (l : Circuit S n) :
    Circuit.unitary (a :: l) = Circuit.unitary l * embedOp a.gate.mat a.wires := by
  simp [Circuit.unitary, List.reverse_cons, List.prod_append]

theorem cu_append {S : Set Gate} {n : ℕ} (l₁ l₂ : Circuit S n) :
    Circuit.unitary (l₁ ++ l₂) = Circuit.unitary l₂ * Circuit.unitary l₁ := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]


/-! ## `T` powers -/

theorem omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add, show Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem id_S' : phaseS = gateT * gateT := by
  unfold phaseS gateT
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext a
  cases a <;> simp [omega_sq]

theorem id_Z' : pauliZ = gateT * gateT * gateT * gateT := by
  unfold pauliZ gateT
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext a
  cases a
  · simp
  · simp only [if_true]
    have h2 := omega_sq
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    set ω := Complex.exp (Complex.I * Real.pi / 4)
    linear_combination (-(ω * ω + Complex.I)) * h2 - hI

theorem id_Sdg' : phaseSdg = gateT * gateT * gateT * gateT * gateT * gateT := by
  unfold phaseSdg gateT
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1; funext a
  cases a
  · simp
  · simp only [if_true]
    have h2 := omega_sq
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    set ω := Complex.exp (Complex.I * Real.pi / 4)
    linear_combination (-(ω * ω * ω * ω + ω * ω * Complex.I + Complex.I * Complex.I)) * h2 -
      Complex.I * hI

/-! ## Lifting circuits along an embedding of wires -/

theorem embedOp_refl {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp M (Function.Embedding.refl (Fin k)) = M := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  rw [if_pos]
  · rfl
  · intro a ha; exact absurd ⟨a, rfl⟩ ha

theorem lift_unitary {S T : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (f : ∀ a : GateApp S k, a.gate ∈ T) (d : Circuit S k) :
    Circuit.unitary (d.map (fun a => (⟨a.gate, f a, a.wires.trans w⟩ : GateApp T n))) =
      embedOp (Circuit.unitary d) w := by
  induction d with
  | nil => simp [cu_nil, embedOp_one]
  | cons a d ih =>
    rw [List.map_cons, cu_cons, cu_cons, ih]
    simp only
    rw [embedOp_trans, embedOp_mul]

theorem cliffT_eq : ConstOverheadCompile.Main.CliffordT = htcxGateSet := rfl

theorem rev_compile {n : ℕ} (G : Gate) (hG : G ∈ QuantumLTF.Membership.gatesRev)
    (w : Fin G.arity ↪ Fin n) :
    ∃ l : List (GateApp htcxGateSet n), l.length ≤ 33 ∧
      (∀ a ∈ l, Set.range a.wires ⊆ Set.range w) ∧ Circuit.unitary l = embedOp G.mat w := by
  obtain ⟨d, hs, hu⟩ := ConstOverheadCompile.Main.Supplement.reversible_to_cliffordT
    ([⟨G, hG, Function.Embedding.refl _⟩] : Circuit QuantumLTF.Membership.gatesRev G.arity)
  refine ⟨d.map (fun a => (⟨a.gate, cliffT_eq ▸ a.mem, a.wires.trans w⟩ : GateApp htcxGateSet n)),
    ?_, ?_, ?_⟩
  · simp only [Circuit.size, List.length_cons, List.length_nil] at hs
    simpa using hs
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha
    rintro _ ⟨i, rfl⟩
    exact ⟨b.wires i, rfl⟩
  · rw [lift_unitary w (fun a => cliffT_eq ▸ a.mem) d, hu, cu_cons, cu_nil, Matrix.one_mul]
    simp only
    rw [embedOp_refl]

/-! ## Per-gate compilation -/

section compile

variable {n : ℕ}

theorem memH' : Gate.ofMatrix1 QAlgorithms.hadamard ∈ htcxGateSet := Set.mem_insert _ _
theorem memT' : Gate.ofMatrix1 gateT ∈ htcxGateSet := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
theorem memC' : Gate.ofMatrix2 cnot ∈ htcxGateSet :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

noncomputable def hA' (w : Fin 1 ↪ Fin n) : GateApp htcxGateSet n := ⟨Gate.ofMatrix1 QAlgorithms.hadamard, memH', w⟩
noncomputable def tA' (w : Fin 1 ↪ Fin n) : GateApp htcxGateSet n := ⟨Gate.ofMatrix1 gateT, memT', w⟩
def cA' (w : Fin 2 ↪ Fin n) : GateApp htcxGateSet n := ⟨Gate.ofMatrix2 cnot, memC', w⟩

theorem E_hA' (w : Fin 1 ↪ Fin n) :
    embedOp (hA' w).gate.mat (hA' w).wires = embedOp (m1 QAlgorithms.hadamard) w := rfl
theorem E_tA' (w : Fin 1 ↪ Fin n) :
    embedOp (tA' w).gate.mat (tA' w).wires = embedOp (m1 gateT) w := rfl
theorem E_cA' (w : Fin 2 ↪ Fin n) :
    embedOp (cA' w).gate.mat (cA' w).wires = embedOp (m2 cnot) w := rfl

/-- the Toffoli gate of `gatesRev` -/
def toffR : Gate :=
  ⟨3, Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0⟩

theorem toffR_mem : toffR ∈ QuantumLTF.Membership.gatesRev :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem toffR_mat : (gToffoliMat 2 : Matrix (Qubits 3) (Qubits 3) ℂ) = toffR.mat := by
  ext y z
  show (if y = Function.update z (Fin.last 2)
      (xor (z (Fin.last 2)) (decide (∀ i : Fin 2, z i.castSucc = true))) then (1 : ℂ) else 0) =
    (if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0)
  have hd : decide (∀ i : Fin 2, z i.castSucc = true) = (z 0 && z 1) := by
    rw [Bool.eq_iff_iff]; simp [Fin.forall_fin_two]
  rw [hd]
  congr 1
  apply propext
  have hl : (Fin.last 2 : Fin 3) = 2 := rfl
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_apply, if_neg (by decide)]
    · rw [Function.update_apply, if_neg (by decide)]
    · rw [Function.update_apply, if_pos (by decide)]; rfl
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · rw [Function.update_apply, if_neg (by decide)]; exact h0
    · rw [Function.update_apply, if_neg (by decide)]; exact h1
    · rw [Function.update_apply, if_pos (by decide)]; exact h2

theorem compile_seq (g : GateApp gqncGateSet n) :
    ∃ l : List (GateApp htcxGateSet n), l.length ≤ 33 ∧
      (∀ a ∈ l, Set.range a.wires ⊆ Set.range g.wires) ∧
      Circuit.unitary l = embedOp g.gate.mat g.wires := by
  obtain ⟨gate, mem, wires⟩ := g
  simp only [gqncGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- H
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 QAlgorithms.hadamard).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨[hA' w], by simp, ?_, ?_⟩
    · intro a ha; simp at ha; subst ha; exact le_rfl
    · show Circuit.unitary [hA' w] = embedOp (m1 QAlgorithms.hadamard) w
      rw [cu_cons, cu_nil, Matrix.one_mul, E_hA']
  · -- X
    exact rev_compile _ (Set.mem_insert _ _) wires
  · -- Z = T⁴
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 pauliZ).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨[tA' w, tA' w, tA' w, tA' w], by simp, ?_, ?_⟩
    · intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> exact le_rfl
    · show Circuit.unitary [tA' w, tA' w, tA' w, tA' w] = embedOp (m1 pauliZ) w
      rw [cu_cons, cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_tA', embedOp_mul,
        embedOp_mul, embedOp_mul, ← m1_mul, ← m1_mul, ← m1_mul, ← id_Z']
  · -- S = T²
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 phaseS).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨[tA' w, tA' w], by simp, ?_, ?_⟩
    · intro a ha; simp at ha; subst ha; exact le_rfl
    · show Circuit.unitary [tA' w, tA' w] = embedOp (m1 phaseS) w
      rw [cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_tA', embedOp_mul, ← m1_mul, ← id_S']
  · -- S† = T⁶
    obtain ⟨w, rfl⟩ : ∃ w : Fin 1 ↪ Fin n,
        (w : Fin (Gate.ofMatrix1 phaseSdg).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨[tA' w, tA' w, tA' w, tA' w, tA' w, tA' w], by simp, ?_, ?_⟩
    · intro a ha; simp at ha; subst ha; exact le_rfl
    · show Circuit.unitary [tA' w, tA' w, tA' w, tA' w, tA' w, tA' w] = embedOp (m1 phaseSdg) w
      rw [cu_cons, cu_cons, cu_cons, cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_tA',
        embedOp_mul, embedOp_mul, embedOp_mul, embedOp_mul, embedOp_mul,
        ← m1_mul, ← m1_mul, ← m1_mul, ← m1_mul, ← m1_mul, ← id_Sdg']
  · -- CNOT
    exact rev_compile _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) wires
  · -- CZ = (I ⊗ H) CNOT (I ⊗ H)
    obtain ⟨w, rfl⟩ : ∃ w : Fin 2 ↪ Fin n,
        (w : Fin (Gate.ofMatrix2 cz).arity ↪ Fin n) = wires := ⟨wires, rfl⟩
    refine ⟨[hA' (u1.trans w), cA' w, hA' (u1.trans w)], by simp, ?_, ?_⟩
    · intro a ha; simp at ha
      rcases ha with rfl | rfl | rfl
      · rintro _ ⟨i, rfl⟩; exact ⟨u1 i, rfl⟩
      · exact le_rfl
      · rintro _ ⟨i, rfl⟩; exact ⟨u1 i, rfl⟩
    · show Circuit.unitary [hA' (u1.trans w), cA' w, hA' (u1.trans w)] = embedOp (m2 cz) w
      rw [cu_cons, cu_cons, cu_cons, cu_nil, Matrix.one_mul, E_hA', E_cA', embedOp_trans,
        embedOp_H_u1, embedOp_mul, embedOp_mul, ← m2_mul, ← m2_mul, ← id_CZ]
  · -- Toffoli
    obtain ⟨l, hl, hr, hu⟩ := rev_compile toffR toffR_mem wires
    refine ⟨l, hl, hr, ?_⟩
    rw [hu]
    show embedOp toffR.mat wires = embedOp (gToffoliMat 2 : Matrix (Qubits 3) (Qubits 3) ℂ) wires
    rw [toffR_mat]
    rfl

end compile

/-! ## Compiling layer by layer (`D` sub-layers per layer) -/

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

/-- the `j`-th piece of a gate sequence (at most one gate) -/
def piece {α : Type} (l : List α) (j : ℕ) : List α := (l.drop j).take 1

theorem piece_length {α : Type} (l : List α) (j : ℕ) : (piece l j).length ≤ 1 := by
  simp [piece]

theorem mem_of_mem_piece {α : Type} {l : List α} {j : ℕ} {a : α} (h : a ∈ piece l j) : a ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem flatten_pieces {α : Type} (D : ℕ) (l : List α) (hl : l.length ≤ D) :
    ((List.range D).map (piece l)).flatten = l := by
  induction D generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ D ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have h1 : (piece l ∘ Nat.succ) = piece (l.drop 1) := by
      funext j; simp [piece, Function.comp, List.drop_drop, Nat.add_comm]
    rw [h1, ih (l.drop 1) (by simp; omega)]
    cases l <;> simp [piece]

theorem zip_prod {M : Type} [Monoid M] (X Y : ℕ → M) (h : ∀ i j, Commute (Y i) (X j))
    (js : List ℕ) :
    (js.map (fun j => X j * Y j)).reverse.prod =
      (js.map X).reverse.prod * (js.map Y).reverse.prod := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, ih]
    have hc : Commute (js.map Y).reverse.prod (X j) := by
      apply Commute.list_prod_left
      intro y hy
      simp only [List.mem_reverse, List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact h i j
    rw [mul_assoc, ← mul_assoc ((js.map Y).reverse.prod), hc.eq]
    simp only [mul_assoc]

variable (seq : GateApp S n → List (GateApp T n))

def subL (gs : Circuit S n) (j : ℕ) : Circuit T n := (gs.map (fun g => piece (seq g) j)).flatten

theorem subL_cons (g : GateApp S n) (gs : Circuit S n) (j : ℕ) :
    subL seq (g :: gs) j = piece (seq g) j ++ subL seq gs j := by
  simp [subL]

theorem subL_range (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (gs : Circuit S n) (j : ℕ) (b : GateApp T n) (hb : b ∈ subL seq gs j) :
    ∃ h ∈ gs, Set.range b.wires ⊆ Set.range h.wires := by
  simp only [subL, List.mem_flatten, List.mem_map] at hb
  obtain ⟨l, ⟨h, hh, rfl⟩, hbl⟩ := hb
  exact ⟨h, hh, hran h b (mem_of_mem_piece hbl)⟩

theorem subL_pairwise (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (gs : Circuit S n)
    (hgs : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) (j : ℕ) :
    (subL seq gs j).Pairwise (fun a b => Disjoint (Set.range a.wires) (Set.range b.wires)) := by
  induction gs with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    rw [subL_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hgs
    refine ⟨pairwise_of_length_le_one _ _ (piece_length _ j), ih hgs.2, ?_⟩
    intro a ha b hb
    obtain ⟨h, hh, hbh⟩ := subL_range seq hran gs j b hb
    exact Disjoint.mono (hran g a (mem_of_mem_piece ha)) hbh (hgs.1 h hh)

def blockL (D : ℕ) (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (L : Layer S n) : LayeredCircuit T n :=
  (List.range D).map fun j => ⟨subL seq L.gates j, subL_pairwise seq hran L.gates L.disjoint j⟩

theorem cu_flatten (ls : List (Circuit T n)) :
    Circuit.unitary ls.flatten = (ls.map Circuit.unitary).reverse.prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons, cu_append, ih]
    simp [List.reverse_cons, List.prod_append]

theorem interleave (D : ℕ) (hlen : ∀ g, (seq g).length ≤ D)
    (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (seq g) = embedOp g.gate.mat g.wires)
    (gs : Circuit S n)
    (hgs : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) :
    ((List.range D).map (fun j => Circuit.unitary (subL seq gs j))).reverse.prod =
      Circuit.unitary gs := by
  induction gs with
  | nil => simp [subL, cu_nil]
  | cons g gs ih =>
    rw [List.pairwise_cons] at hgs
    simp only [subL_cons, cu_append]
    have hc : ∀ i j : ℕ, Commute (Circuit.unitary (piece (seq g) i))
        (Circuit.unitary (subL seq gs j)) := by
      intro i j
      apply commute_circuits
      intro a ha b hb
      obtain ⟨h, hh, hbh⟩ := subL_range seq hran gs j b hb
      exact Disjoint.mono (hran g a (mem_of_mem_piece ha)) hbh (hgs.1 h hh)
    rw [zip_prod (fun j => Circuit.unitary (subL seq gs j))
      (fun j => Circuit.unitary (piece (seq g) j)) hc, ih hgs.2, cu_cons]
    congr 1
    have := cu_flatten ((List.range D).map (piece (seq g)))
    rw [flatten_pieces D (seq g) (hlen g), List.map_map] at this
    rw [← huni g, this]
    rfl

theorem blockL_unitary (D : ℕ) (hlen : ∀ g, (seq g).length ≤ D)
    (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (seq g) = embedOp g.gate.mat g.wires) (L : Layer S n) :
    LayeredCircuit.unitary (blockL seq D hran L) = Circuit.unitary L.gates := by
  rw [← interleave seq D hlen hran huni L.gates L.disjoint]
  simp only [blockL, LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_map, cu_flatten]
  rfl

theorem lc_unitary_cons' (L : Layer S n) (c : LayeredCircuit S n) :
    LayeredCircuit.unitary (L :: c) = LayeredCircuit.unitary c * Circuit.unitary L.gates := by
  simp only [LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_cons, List.flatten_cons, cu_append]

theorem lc_unitary_append' (c₁ c₂ : LayeredCircuit T n) :
    LayeredCircuit.unitary (c₁ ++ c₂) = LayeredCircuit.unitary c₂ * LayeredCircuit.unitary c₁ := by
  simp only [LayeredCircuit.unitary, LayeredCircuit.toCircuit, List.map_append, List.flatten_append,
    cu_append]

theorem compiled_unitary (D : ℕ) (hlen : ∀ g, (seq g).length ≤ D)
    (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (huni : ∀ g, Circuit.unitary (seq g) = embedOp g.gate.mat g.wires) (c : LayeredCircuit S n) :
    LayeredCircuit.unitary (c.flatMap (blockL seq D hran)) = LayeredCircuit.unitary c := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [List.flatMap_cons, lc_unitary_append', ih, blockL_unitary seq D hlen hran huni,
      lc_unitary_cons']

theorem compiled_depth (D : ℕ) (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (c : LayeredCircuit S n) :
    LayeredCircuit.depth (c.flatMap (blockL seq D hran)) = D * LayeredCircuit.depth c := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    simp only [LayeredCircuit.depth] at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih]
    simp [blockL]; ring

theorem subL_length (gs : Circuit S n) (j : ℕ) : (subL seq gs j).length ≤ gs.length := by
  induction gs with
  | nil => simp [subL]
  | cons g gs ih =>
    rw [subL_cons, List.length_append, List.length_cons]
    have := piece_length (seq g) j
    omega

theorem sum_range_le (D c : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ c) :
    ((List.range D).map f).sum ≤ D * c := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hf D
    rw [Nat.succ_mul]; omega

theorem compiled_size (D : ℕ) (hran : ∀ g, ∀ a ∈ seq g, Set.range a.wires ⊆ Set.range g.wires)
    (c : LayeredCircuit S n) :
    LayeredCircuit.size (c.flatMap (blockL seq D hran)) ≤ D * LayeredCircuit.size c := by
  induction c with
  | nil => simp [LayeredCircuit.size]
  | cons L c ih =>
    simp only [LayeredCircuit.size] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hb : ((blockL seq D hran L).map fun l => l.gates.length).sum ≤ D * L.gates.length := by
      simp only [blockL, List.map_map]
      exact sum_range_le D _ _ (fun j => subL_length seq L.gates j)
    rw [Nat.mul_add]
    omega

end layering

end CW

open CW in
/-- **Exact compilation of `G_QNC` into `{H, T, CNOT}`** (Vasconcelos, *Depth-Optimal Quantum
Compilation*, arXiv:2609.34659, Theorem 1, p.6; §3.2.1, p.16). -/
theorem solution :
    ∃ C : ℕ, ∀ (n : ℕ) (c : LayeredCircuit gqncGateSet n),
      ∃ c' : LayeredCircuit htcxGateSet n,
        c'.unitary = c.unitary ∧ c'.depth ≤ C * c.depth ∧ c'.size ≤ C * c.size := by
  refine ⟨33, fun n c => ?_⟩
  choose seq hlen hran huni using fun g => CW.compile_seq (n := n) g
  refine ⟨c.flatMap (blockL seq 33 hran), compiled_unitary seq 33 hlen hran huni c, ?_,
    compiled_size seq 33 hran c⟩
  rw [compiled_depth]
