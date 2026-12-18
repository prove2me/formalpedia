-- Prove2me | solution 1 for TriangleMagic.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:25:32.697682+00:00
-- url     : https://prove2.me/submissions/8447d578-6a43-460e-bff1-0332754e4105

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace W77T7

/-! ## Single-qubit Paulis and tensor products -/

lemma sum_prod_univ {Q : Type} [Fintype Q] [DecidableEq Q] (g : Q → Bool → ℂ) :
    ∑ x : Q → Bool, ∏ q, g q (x q) = ∏ q, ∑ b, g q b := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma pauli1_ff (a : Fin 4) : pauli1 a false false = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauli1_ft (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a false true = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma pauli1_tf (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a true false = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma tensorOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a c
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_univ (fun q b => M q (a q) b * N q b (c q))

lemma tensorOp_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a c
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h q => by rw [h]⟩

lemma trace_tensorOp {Q : Type} [Fintype Q] [DecidableEq Q] (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  exact sum_prod_univ (fun q b => M q b b)

lemma pauliOp_zero {Q : Type} [Fintype Q] [DecidableEq Q] : pauliOp (0 : PauliWord Q) = 1 := by
  simp only [pauliOp, Pi.zero_apply, pauli1_zero]
  exact tensorOp_one

lemma pauliOp_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    pauliOp P * pauliOp P = 1 := by
  rw [pauliOp, tensorOp_mul]
  simp only [pauli1_mul_self]
  exact tensorOp_one

lemma trace_pauliOp_ne {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) (hP : P ≠ 0) :
    (pauliOp P).trace = 0 := by
  rw [pauliOp, trace_tensorOp]
  obtain ⟨q, hq⟩ : ∃ q, P q ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [pauli1_trace, if_neg hq]

/-! ## Stabilizer groups -/

/-- The defining properties of the stabilizer group of a pure stabilizer state (without the
cardinality condition). -/
def SG {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) : Prop :=
  S ⊆ pauliGroup Q ∧ (1 : Op Q) ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧
    (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ (-1 : Op Q) ∉ S

lemma pauliGroup_finite (Q : Type) [Fintype Q] [DecidableEq Q] : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun jP : Fin 4 × PauliWord Q =>
      (Complex.I ^ (jP.1 : ℕ)) • pauliOp jP.2) := by
    ext M
    simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
  rw [this]
  exact Set.finite_range _

lemma SG.finite {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) :
    S.Finite :=
  (pauliGroup_finite Q).subset hS.1

lemma I_pow_sq (j : ℕ) : (Complex.I ^ j) ^ 2 = 1 ∨ (Complex.I ^ j) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd j with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma SG.sq {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) : g * g = 1 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  have hgg : ((Complex.I ^ (j : ℕ)) • pauliOp P) * ((Complex.I ^ (j : ℕ)) • pauliOp P) =
      ((Complex.I ^ (j : ℕ)) ^ 2) • (1 : Op Q) := by
    rw [smul_mul_smul_comm, pauliOp_mul_self, ← pow_two]
  rw [hgg]
  rcases I_pow_sq (j : ℕ) with h | h
  · rw [h, one_smul]
  · exfalso
    apply hS.2.2.2.2
    have := hS.2.2.1 _ hg _ hg
    rw [hgg, h, neg_one_smul] at this
    exact this

lemma SG.trace {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) (hg1 : g ≠ 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  by_cases hP : P = 0
  · exfalso
    subst hP
    rw [pauliOp_zero] at hg hg1
    have hsq := hS.sq hg
    rw [smul_mul_smul_comm, one_mul] at hsq
    have hsq' : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hsq' with h2 | h2
    · exact hg1 (by rw [h2, one_smul])
    · apply hS.2.2.2.2
      rw [h2, neg_one_smul] at hg
      exact hg
  · rw [Matrix.trace_smul, trace_pauliOp_ne P hP, smul_zero]


/-! ## The averaging projector of a stabilizer group -/

/-- `Π_S = |S|⁻¹ Σ_{g ∈ S} g`. -/
noncomputable def avgP {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) (hf : S.Finite) :
    Op Q :=
  ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g

section avg

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)}

lemma card_ne_zero_of_SG (hS : SG S) (hf : S.Finite) : (hf.toFinset.card : ℂ) ≠ 0 := by
  have : 0 < hf.toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using hS.2.1⟩
  exact_mod_cast this.ne'

lemma avgP_mul_left (hS : SG S) (hf : S.Finite) {h : Op Q} (hh : h ∈ S) :
    h * avgP S hf = avgP S hf := by
  unfold avgP
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun g => h * g) (fun g => h * g)
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rfl

lemma avgP_idem (hS : SG S) (hf : S.Finite) : avgP S hf * avgP S hf = avgP S hf := by
  have e : avgP S hf * avgP S hf =
      ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g * avgP S hf := by
    calc avgP S hf * avgP S hf =
        (((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g) * avgP S hf := rfl
      _ = _ := by rw [Matrix.smul_mul, Finset.sum_mul]
  rw [e]
  have : ∀ g ∈ hf.toFinset, g * avgP S hf = avgP S hf := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact avgP_mul_left hS hf hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_fix (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) (hv : ∀ g ∈ S, g *ᵥ v = v) :
    avgP S hf *ᵥ v = v := by
  unfold avgP
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have : ∀ g ∈ hf.toFinset, g *ᵥ v = v := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hv g hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_inv (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) {h : Op Q} (hh : h ∈ S) :
    h *ᵥ (avgP S hf *ᵥ v) = avgP S hf *ᵥ v := by
  rw [Matrix.mulVec_mulVec, avgP_mul_left hS hf hh]

lemma avgP_trace (hS : SG S) (hf : S.Finite) :
    (avgP S hf).trace = (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  unfold avgP
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
  · rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    push_cast
    ring
  · intro g hg hg1
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.trace hg hg1
  · intro h
    exact absurd (by simpa using hS.2.1) h

lemma avgP_finrank (hS : SG S) (hf : S.Finite) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP S hf))) : ℂ) =
      (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  have hidem : IsIdempotentElem (Matrix.toLin' (avgP S hf)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, avgP_idem hS hf]
  rw [← avgP_trace hS hf, ← Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace]

end avg


lemma stab_range {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    (hf : S.Finite) (hcard : S.ncard = 2 ^ Fintype.card Q) (ψ : (Q → Bool) → ℂ) (hψ0 : ψ ≠ 0)
    (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ) (v : (Q → Bool) → ℂ) : ∃ c : ℂ, avgP S hf *ᵥ v = c • ψ := by
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S hf))) = 1 := by
    have h := avgP_finrank hS hf
    rw [← Set.ncard_eq_toFinset_card S hf, hcard] at h
    push_cast at h
    rw [div_self (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hψmem : ψ ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨ψ, by rw [toLin'_apply, avgP_fix hS hf ψ hfix]⟩
  have hvmem : avgP S hf *ᵥ v ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨v, by rw [toLin'_apply]⟩
  have hne : (⟨ψ, hψmem⟩ : LinearMap.range (toLin' (avgP S hf))) ≠ 0 := by
    intro h
    apply hψ0
    exact congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hrank ⟨_, hvmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm


/-! ## Overlaps of stabilizer states -/

lemma pauli1_conjTranspose (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply]

lemma pauliOp_conjTranspose {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, tensorOp, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro q _
  have := congrFun (congrFun (pauli1_conjTranspose (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma pauli1_trace_mul (a b : Fin 4) : (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma trace_pauliOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (P R : PauliWord Q) :
    (pauliOp P * pauliOp R).trace = if P = R then (2 : ℂ) ^ Fintype.card Q else 0 := by
  rw [pauliOp, pauliOp, tensorOp_mul, trace_tensorOp]
  simp only [pauli1_trace_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨q, hq⟩ : ∃ q, P q ≠ R q := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

section ovlsec

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma SG.herm {S : Set (Op Q)} (hS : SG S) {g : Op Q} (hg : g ∈ S) : gᴴ = g := by
  have hsq := hS.sq hg
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  rw [Matrix.conjTranspose_smul, pauliOp_conjTranspose]
  congr 1
  rcases mul_self_eq_one_iff.mp hc with h | h
  · rw [h, star_one]
  · rw [h, star_neg, star_one]

lemma avgP_herm {S : Set (Op Q)} (hS : SG S) (hf : S.Finite) : (avgP S hf)ᴴ = avgP S hf := by
  unfold avgP
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.herm hg

lemma dot_herm (A : Op Q) (hA : Aᴴ = A) (x y : (Q → Bool) → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]

/-- The projector of a stabilizer state is the average of its stabilizer group. -/
lemma proj_eq_avgP (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : proj ψ = avgP S hf := by
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  have hAv : ∀ v, avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    intro v
    obtain ⟨c, hc⟩ := stab_range hS hf hcard ψ hψ0 hfix v
    have h1 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = c := by
      rw [hc, dotProduct_smul, hψψ, smul_eq_mul, mul_one]
    have h2 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = star ψ ⬝ᵥ v := by
      rw [dot_herm _ (avgP_herm hS hf), avgP_fix hS hf ψ hfix]
    rw [hc, ← h1, h2]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hAv, proj, vecMulVec_mulVec, op_smul_eq_smul]

lemma ovl_proj (ψ φ : (Q → Bool) → ℂ) :
    ovl (proj ψ) (proj φ) = Complex.normSq (star ψ ⬝ᵥ φ) := by
  simp only [ovl, proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, dotProduct]
  have key : ∑ i, ∑ j, ψ i * star (ψ j) * (φ j * star (φ i)) =
      ((Complex.normSq (∑ x, star (ψ x) * φ x) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  rw [key, Complex.ofReal_re]


lemma pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have := pauliOp_mul_self P
  rw [h, zero_mul] at this
  have h2 := congrFun (congrFun this (fun _ => false)) (fun _ => false)
  simp at h2

lemma I_pow_pm (S : Set (Op Q)) (hS : SG S) (j : Fin 4) (P : PauliWord Q)
    (h : (Complex.I ^ (j : ℕ)) • pauliOp P ∈ S) :
    Complex.I ^ (j : ℕ) = 1 ∨ Complex.I ^ (j : ℕ) = -1 := by
  have hsq := hS.sq h
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  exact mul_self_eq_one_iff.mp hc

lemma trace_one_Q : (1 : Op Q).trace = (2 : ℂ) ^ Fintype.card Q := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

lemma trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) {g h : Op Q} (hg : g ∈ S)
    (hh : h ∈ T) :
    (g * h).trace.re = (if h = g then (2 : ℝ) ^ Fintype.card Q else 0) +
      (if h = -g then -(2 : ℝ) ^ Fintype.card Q else 0) := by
  obtain ⟨a, P, rfl⟩ := hS.1 hg
  obtain ⟨b, R, rfl⟩ := hT.1 hh
  have hP0 := pauliOp_ne_zero P
  have ha := I_pow_pm S hS a P hg
  have hb := I_pow_pm T hT b R hh
  by_cases hPR : P = R
  · subst hPR
    have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp P) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (1 : Op Q) := by
      rw [smul_mul_smul_comm, pauliOp_mul_self]
    rw [e, Matrix.trace_smul, trace_one_Q, smul_eq_mul]
    have hne : (-1 : ℂ) • pauliOp P ≠ (1 : ℂ) • pauliOp P := by
      intro h
      apply hP0
      have : (2 : ℂ) • pauliOp P = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← one_smul ℂ (pauliOp P)]
        rw [← h, neg_one_smul, neg_add_cancel]
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have hnn : ∀ c : ℂ, c ≠ 0 → c • pauliOp P ≠ -(c • pauliOp P) := by
      intro c hc h
      have : (2 : ℂ) • (c • pauliOp P) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      rcases smul_eq_zero.mp this with h2 | h2
      · exact two_ne_zero h2
      · rcases smul_eq_zero.mp h2 with h3 | h3
        · exact hc h3
        · exact hP0 h3
    have h2re : ((2 : ℂ) ^ Fintype.card Q).re = (2 : ℝ) ^ Fintype.card Q := by
      rw [show (2 : ℂ) ^ Fintype.card Q = (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [if_pos rfl, if_neg (hnn 1 one_ne_zero)]
      simp [h2re]
    · rw [if_neg hne, if_pos (by rw [neg_one_smul, one_smul])]
      simp [h2re]
    · rw [if_neg (Ne.symm hne), if_pos (by rw [neg_one_smul, one_smul, neg_neg])]
      simp [h2re]
    · rw [if_pos rfl, if_neg (hnn (-1) (by norm_num))]
      simp [h2re]
  · have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp R) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (pauliOp P * pauliOp R) := by
      rw [smul_mul_smul_comm]
    rw [e, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero, Complex.zero_re]
    have t1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero]
    have t2 : (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace =
        Complex.I ^ (a : ℕ) * (2 : ℂ) ^ Fintype.card Q := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, smul_eq_mul]
    have hIa : Complex.I ^ (a : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne1 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ (Complex.I ^ (a : ℕ)) • pauliOp P := by
      intro h
      have h1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace =
          (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace := by rw [h]
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 h1.symm
    have hne2 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ -((Complex.I ^ (a : ℕ)) • pauliOp P) := by
      intro h
      have h1 := congrArg (fun M => (pauliOp P * M).trace) h
      simp only [Matrix.mul_neg, Matrix.trace_neg] at h1
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 (neg_eq_zero.mp h1.symm)
    rw [if_neg hne1, if_neg hne2]
    simp

open scoped Classical in
/-- `Σ_{g ∈ S, h ∈ T} Re Tr(gh) = 2^N (|S ∩ T| − |S ∩ (−T)|)`. -/
lemma sum_trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) (hfS : S.Finite)
    (hfT : T.Finite) :
    ∑ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (2 : ℝ) ^ Fintype.card Q * (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) := by
  classical
  have inner : ∀ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (if g ∈ T then (2 : ℝ) ^ Fintype.card Q else 0) +
        (if -g ∈ T then -(2 : ℝ) ^ Fintype.card Q else 0) := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [Finset.sum_congr rfl (fun h hh => trace_pair hS hT hg ((Set.Finite.mem_toFinset hfT).mp hh)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset]
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

open scoped Classical in
lemma ovl_formula (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S) (hT : SG T)
    (hfS : S.Finite) (hfT : T.Finite)
    (hcS : S.ncard = 2 ^ Fintype.card Q) (hcT : T.ncard = 2 ^ Fintype.card Q)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hnS : ∑ a, ‖ψ a‖ ^ 2 = 1) (hnT : ∑ a, ‖φ a‖ ^ 2 = 1) :
    ovl (proj ψ) (proj φ) = (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) / (2 : ℝ) ^ Fintype.card Q := by
  rw [proj_eq_avgP ψ S hS hfS hcS hfixS hnS, proj_eq_avgP φ T hT hfT hcT hfixT hnT]
  have hcS' : (hfS.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card S hfS, hcS]
    push_cast
    ring
  have hcT' : (hfT.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card T hfT, hcT]
    push_cast
    ring
  simp only [ovl, avgP]
  rw [hcS', hcT', Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul_sum, smul_smul,
    Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  have e : ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ((2 : ℂ) ^ Fintype.card Q)⁻¹ =
      ((((2 : ℝ) ^ Fintype.card Q)⁻¹ * ((2 : ℝ) ^ Fintype.card Q)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum]
  rw [sum_trace_pair hS hT hfS hfT]
  have h2 : (2 : ℝ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp


lemma neg_not_mem (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hne : ovl (proj ψ) (proj φ) ≠ 0) : ∀ g ∈ S, -g ∉ T := by
  intro g hg hgT
  apply hne
  have h1 : g *ᵥ φ = -φ := by
    have := hfixT _ hgT
    rw [Matrix.neg_mulVec] at this
    calc g *ᵥ φ = -(-(g *ᵥ φ)) := (neg_neg _).symm
      _ = -φ := by rw [this]
  have h2 : star ψ ⬝ᵥ φ = -(star ψ ⬝ᵥ φ) := by
    have := dot_herm g (hS.herm hg) ψ φ
    rw [h1, hfixS g hg, dotProduct_neg] at this
    exact this.symm
  have h3 : star ψ ⬝ᵥ φ = 0 := by
    have : (2 : ℂ) * (star ψ ⬝ᵥ φ) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [ovl_proj, h3, map_zero]

lemma inter_SG {S T : Set (Op Q)} (hS : SG S) (hT : SG T) : SG (S ∩ T) :=
  ⟨fun g hg => hS.1 hg.1, ⟨hS.2.1, hT.2.1⟩,
    fun g hg h hh => ⟨hS.2.2.1 g hg.1 h hh.1, hT.2.2.1 g hg.2 h hh.2⟩,
    fun g hg h hh => hS.2.2.2.1 g hg.1 h hh.1, fun h => hS.2.2.2.2 h.1⟩

lemma card_pow_two {G : Set (Op Q)} (hG : SG G) (hf : G.Finite) :
    ∃ j : ℕ, hf.toFinset.card = 2 ^ j := by
  have h := avgP_finrank hG hf
  have hc := card_ne_zero_of_SG hG hf
  have h2 : (Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) : ℂ) *
      (hf.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [h]
    field_simp
  have h3 : Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) * hf.toFinset.card =
      2 ^ Fintype.card Q := by
    exact_mod_cast h2
  have hdvd : hf.toFinset.card ∣ 2 ^ Fintype.card Q := ⟨_, by rw [← h3, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hj⟩

open scoped Classical in
lemma index_two {S₁ S₂ T : Set (Op Q)} (h1 : SG S₁) (h2 : SG S₂) (hT : SG T) (hf1 : S₁.Finite)
    (hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card) :
    (hf1.toFinset.filter (fun g => g ∈ T)).card ≤
      2 * (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
  set S1f := hf1.toFinset with hS1f
  have hA : (S1f.filter (fun g => g ∈ T)).card =
      (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card + (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S1f.filter (fun g => g ∈ T))
      (fun g => g ∈ S₂)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2 <;> (ext g; simp only [Finset.mem_filter]; tauto)
  by_cases hex : ∃ a₀ ∈ S1f, a₀ ∈ T ∧ a₀ ∉ S₂
  · obtain ⟨a₀, ha₀S, ha₀T, ha₀n⟩ := hex
    have ha₀S' : a₀ ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha₀S
    have hkey : ∀ a ∈ S1f, a ∉ S₂ → a₀ * a ∈ S₂ := by
      intro a ha han
      set Bf := S1f.filter (fun g => g ∈ S₂) with hBf
      set Cf := S1f.filter (fun g => g ∉ S₂) with hCf
      have hcard : Bf.card = Cf.card := by
        have h3 : Bf.card + Cf.card = S1f.card :=
          Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ S₂)
        omega
      have hmaps : ∀ b (hb : b ∈ Bf), a₀ * b ∈ Cf := by
        intro b hb
        rw [hBf, Finset.mem_filter] at hb
        rw [hCf, Finset.mem_filter]
        have hbS : b ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp hb.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' b hbS), ?_⟩
        intro hm
        apply ha₀n
        have : a₀ * b * b = a₀ := by rw [mul_assoc, h1.sq hbS, mul_one]
        rw [← this]
        exact h2.2.2.1 _ hm _ hb.2
      have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a₀ * b₁ = a₀ * b₂ → b₁ = b₂ := by
        intro b₁ b₂ _ _ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
      have haC : a ∈ Cf := by
        rw [hCf, Finset.mem_filter]
        exact ⟨ha, han⟩
      obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a₀ * b) hmaps hinj
        (le_of_eq hcard.symm) a haC
      rw [hab, ← mul_assoc, h1.sq ha₀S', one_mul]
      rw [hBf, Finset.mem_filter] at hb
      exact hb.2
    have hDE : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card ≤
        (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a₀ * a)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        have haS : a ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' a haS), hkey a ha.1 ha.2.2,
          hT.2.2.1 a₀ ha₀T a ha.2.1⟩
      · intro b₁ hb₁ b₂ hb₂ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
    omega
  · push Not at hex
    have hD : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg hgg
      exact hgg.2 (hex g hg hgg.1)
    omega



/-! ## Nearest-neighbour triples -/

lemma vnorm_ne (v : (Q → Bool) → ℂ) (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h
  apply hv
  funext x
  have h2 : ∑ y, Complex.normSq (v y) = 0 := by
    have := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro y _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (v y))).mp h2 x
    (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp this

lemma dot_conj (u v : (Q → Bool) → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma three_orth (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u₁ u₂ u₃ : (Q → Bool) → ℂ) (h1 : u₁ ∈ V) (h2 : u₂ ∈ V) (h3 : u₃ ∈ V)
    (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (o12 : star u₁ ⬝ᵥ u₂ = 0) (o13 : star u₁ ⬝ᵥ u₃ = 0) (o23 : star u₂ ⬝ᵥ u₃ = 0) : False := by
  have o21 : star u₂ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o12, star_zero]
  have o31 : star u₃ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o13, star_zero]
  have o32 : star u₃ ⬝ᵥ u₂ = 0 := by rw [dot_conj, o23, star_zero]
  let v : Fin 3 → (Q → Bool) → ℂ := ![u₁, u₂, u₃]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hd : ∀ w : (Q → Bool) → ℂ, star w ⬝ᵥ (∑ i, g i • v i) = 0 := by
      intro w
      rw [hg, dotProduct_zero]
    simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hd
    fin_cases i
    · have := hd u₁
      rw [o12, o13, mul_zero, mul_zero, add_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₁ n1)
    · have := hd u₂
      rw [o21, o23, mul_zero, mul_zero, zero_add, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₂ n2)
    · have := hd u₃
      rw [o31, o32, mul_zero, mul_zero, zero_add, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₃ n3)
  have hspan : Submodule.span ℂ (Set.range v) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin, hV] at this
  omega

open scoped Classical in
lemma coset_two {A B : Set (Op Q)} (hA : SG A) (hB : SG B) (hfA : A.Finite)
    (hcard : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    {a x : Op Q} (ha : a ∈ A) (haB : a ∉ B) (hx : x ∈ A) (hxB : x ∉ B) : a * x ∈ B := by
  set S1f := hfA.toFinset with hS1f
  set Bf := S1f.filter (fun g => g ∈ B) with hBf
  set Cf := S1f.filter (fun g => g ∉ B) with hCf
  have hcard' : Bf.card = Cf.card := by
    have h3 : Bf.card + Cf.card = S1f.card :=
      Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ B)
    omega
  have hmaps : ∀ b (hb : b ∈ Bf), a * b ∈ Cf := by
    intro b hb
    rw [hBf, Finset.mem_filter] at hb
    rw [hCf, Finset.mem_filter]
    have hbS : b ∈ A := (Set.Finite.mem_toFinset hfA).mp hb.1
    refine ⟨(Set.Finite.mem_toFinset hfA).mpr (hA.2.2.1 a ha b hbS), ?_⟩
    intro hm
    apply haB
    have : a * b * b = a := by rw [mul_assoc, hA.sq hbS, mul_one]
    rw [← this]
    exact hB.2.2.1 _ hm _ hb.2
  have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a * b₁ = a * b₂ → b₁ = b₂ := by
    intro b₁ b₂ _ _ h
    have := congrArg (fun M => a * M) h
    simp only [← mul_assoc, hA.sq ha, one_mul] at this
    exact this
  have hxC : x ∈ Cf := by
    rw [hCf, Finset.mem_filter]
    exact ⟨(Set.Finite.mem_toFinset hfA).mpr hx, hxB⟩
  obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a * b) hmaps hinj
    (le_of_eq hcard'.symm) x hxC
  rw [hab, ← mul_assoc, hA.sq ha, one_mul]
  rw [hBf, Finset.mem_filter] at hb
  exact hb.2


lemma avgP_apply_eq (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (v : (Q → Bool) → ℂ) :
    avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  rw [← proj_eq_avgP ψ S hS hf hcard hfix hn, proj, vecMulVec_mulVec, op_smul_eq_smul]

/-- A Pauli element commuting with a maximal stabilizer group belongs to it up to sign. -/
lemma max_comm (ψ : (Q → Bool) → ℂ) (A : Set (Op Q)) (hA : SG A) (hfA : A.Finite)
    (hcard : A.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ A, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) {c : Op Q} (hcP : c ∈ pauliGroup Q) (hc2 : c * c = 1)
    (hcm : c ≠ -1) (hcomm : ∀ g ∈ A, g * c = c * g) : c ∈ A ∨ -c ∈ A := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hcA, hncA⟩ := hcon
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  -- `cψ = λψ`
  have hcfix : ∀ g ∈ A, g *ᵥ (c *ᵥ ψ) = c *ᵥ ψ := by
    intro g hg
    rw [Matrix.mulVec_mulVec, hcomm g hg, ← Matrix.mulVec_mulVec, hfix g hg]
  set lam := star ψ ⬝ᵥ (c *ᵥ ψ) with hlam
  have hcψ : c *ᵥ ψ = lam • ψ := by
    rw [← avgP_fix hA hfA _ hcfix, avgP_apply_eq ψ A hA hfA hcard hfix hn]
  have hlam2 : lam * lam = 1 := by
    have h1 : c *ᵥ (c *ᵥ ψ) = ψ := by rw [Matrix.mulVec_mulVec, hc2, Matrix.one_mulVec]
    have h2 : c *ᵥ (c *ᵥ ψ) = (lam * lam) • ψ := by
      rw [hcψ, Matrix.mulVec_smul, hcψ, smul_smul]
    have : (lam * lam - 1) • ψ = 0 := by rw [sub_smul, ← h2, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h1 | h1
    · linear_combination h1
    · exact absurd h1 hψ0
  -- the group `{1, c}`
  set T : Set (Op Q) := {1, c} with hT
  have hTSG : SG T := by
    refine ⟨?_, by simp [hT], ?_, ?_, ?_⟩
    · intro g hg
      rcases hg with rfl | rfl
      · exact ⟨0, 0, by simp [pauliOp_zero]⟩
      · exact hcP
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [hT, hc2]
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
        first
          | exact Commute.one_left _
          | exact Commute.one_right _
          | exact Commute.refl _
    · intro hm
      rcases hm with h | h
      · have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
        simp at this
        norm_num at this
      · exact hcm h.symm
  -- trace computation
  have hcT : c ∈ T := by simp [hT]
  have hsum : ∑ g ∈ hfA.toFinset, (g * c).trace.re = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [trace_pair hA hTSG hg hcT]
    have h1 : c ≠ g := fun h => hcA (h ▸ hg)
    have h2 : c ≠ -g := fun h => hncA (by rw [h, neg_neg]; exact hg)
    rw [if_neg h1, if_neg h2, add_zero]
  have htr : (avgP A hfA * c).trace = lam := by
    rw [← proj_eq_avgP ψ A hA hfA hcard hfix hn]
    simp only [proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, hlam,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htr2 : (avgP A hfA * c).trace.re = 0 := by
    unfold avgP
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    have e : ((hfA.toFinset.card : ℂ)⁻¹) = (((hfA.toFinset.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, hsum, mul_zero]
  rw [htr] at htr2
  rcases mul_self_eq_one_iff.mp hlam2 with h | h
  · rw [h] at htr2; norm_num at htr2
  · rw [h] at htr2; norm_num at htr2

open scoped Classical in
/-- In a nearest-neighbour configuration the pairwise intersections coincide. -/
lemma inter_sub (ψA ψB : (Q → Bool) → ℂ) {A B C : Set (Op Q)} (hA : SG A) (hB : SG B)
    (hC : SG C) (hfA : A.Finite) (hfB : B.Finite) (hcardA : A.ncard = 2 ^ Fintype.card Q)
    (hfixA : ∀ g ∈ A, g *ᵥ ψA = ψA) (hnA : ∑ a, ‖ψA a‖ ^ 2 = 1)
    (hAB : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    (hAC : 2 * (hfA.toFinset.filter (fun g => g ∈ C)).card = hfA.toFinset.card)
    (hBC : 2 * (hfB.toFinset.filter (fun g => g ∈ C)).card = hfB.toFinset.card)
    (hABcard : hfA.toFinset.card = hfB.toFinset.card)
    (hnoAB : ∀ g ∈ A, -g ∉ B) : ∀ x ∈ A, x ∈ C → x ∈ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haA, haC, haB⟩ := hcon
  -- some `c ∈ B ∩ C` lies outside `A`
  obtain ⟨c, hcB, hcC, hcA⟩ : ∃ c ∈ B, c ∈ C ∧ c ∉ A := by
    by_contra h
    push Not at h
    have hsub : hfB.toFinset.filter (fun g => g ∈ C) ⊆ hfA.toFinset.filter (fun g => g ∈ C) := by
      intro g hg
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
      exact ⟨h g hg.1 hg.2, hg.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have : a ∈ hfB.toFinset.filter (fun g => g ∈ C) := by
      rw [heq]
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨haA, haC⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact haB this.1
  -- `c` commutes with all of `A`
  have hcomm : ∀ g ∈ A, g * c = c * g := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact (hB.2.2.2.1 x hxB c hcB).eq
    · have hax : a * x ∈ B := coset_two hA hB hfA hAB haA haB hx hxB
      have e : x = a * (a * x) := by rw [← mul_assoc, hA.sq haA, one_mul]
      rw [e]
      have h1 : a * c = c * a := (hC.2.2.2.1 a haC c hcC).eq
      have h2 : (a * x) * c = c * (a * x) := (hB.2.2.2.1 _ hax c hcB).eq
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hcm : c ≠ -1 := fun h => hB.2.2.2.2 (h ▸ hcB)
  rcases max_comm ψA A hA hfA hcardA hfixA hnA (hB.1 hcB) (hB.sq hcB) hcm hcomm with h | h
  · exact hcA h
  · exact hnoAB _ h (by rw [neg_neg]; exact hcB)


lemma dot_self_one (ψ : (Q → Bool) → ℂ) (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : star ψ ⬝ᵥ ψ = 1 := by
  simp only [dotProduct, Pi.star_apply]
  have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [this]
  rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]

lemma dot_self_real (w : (Q → Bool) → ℂ) :
    star w ⬝ᵥ w = ((∑ x, Complex.normSq (w x) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- The two-dimensional computation. -/
lemma two_dim (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u v w : (Q → Bool) → ℂ) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hu1 : star u ⬝ᵥ u = 1) (hv1 : star v ⬝ᵥ v = 1)
    (huv : Complex.normSq (star u ⬝ᵥ v) = 1 / 2) (huw : star u ⬝ᵥ w = 0) :
    Complex.normSq (star v ⬝ᵥ w) = (∑ x, Complex.normSq (w x)) / 2 := by
  set Wr := ∑ x, Complex.normSq (w x) with hWr
  have hW : star w ⬝ᵥ w = (Wr : ℂ) := dot_self_real w
  by_cases hw0 : w = 0
  · subst hw0
    simp [hWr]
  have hWne : star w ⬝ᵥ w ≠ 0 := vnorm_ne w hw0
  set α := star u ⬝ᵥ v with hα
  set β := (star w ⬝ᵥ v) / (star w ⬝ᵥ w) with hβ
  set r := v - α • u - β • w with hr
  have hwu : star w ⬝ᵥ u = 0 := by rw [dot_conj, huw, star_zero]
  have hur : star u ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hu1, huw,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
  have hwr : star w ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hwu,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero, hβ]
    field_simp
    ring
  have hrV : r ∈ V := by
    rw [hr]
    exact V.sub_mem (V.sub_mem hv (V.smul_mem _ hu)) (V.smul_mem _ hw)
  have hr0 : r = 0 := by
    by_contra hr0
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, dotProduct_zero] at hu1
      exact zero_ne_one hu1
    exact three_orth V hV u w r hu hw hrV hu0 hw0 hr0 huw hur hwr
  have hvdec : v = α • u + β • w := by
    have : v - α • u - β • w = 0 := hr0
    rw [sub_sub, sub_eq_zero] at this
    exact this
  -- `⟨v, w⟩ = conj β ⟨w, w⟩`
  have hvw : star v ⬝ᵥ w = star β * (Wr : ℂ) := by
    rw [hvdec, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      huw, hW, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  -- `1 = |α|² + |β|² W`
  have hvv : star v ⬝ᵥ v = star α * α + star β * β * (Wr : ℂ) := by
    rw [hvdec]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hu1, huw, hwu, hW, smul_eq_mul]
    ring
  rw [hv1] at hvv
  have hre := congrArg Complex.re hvv
  simp only [Complex.one_re] at hre
  have e1 : (star α * α).re = Complex.normSq α := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have e2 : (star β * β * (Wr : ℂ)).re = Complex.normSq β * Wr := by
    rw [Complex.star_def, Complex.re_mul_ofReal]
    congr 1
    rw [mul_comm, Complex.mul_conj]
    simp
  rw [Complex.add_re, e1, e2] at hre
  have hα2 : Complex.normSq α = 1 / 2 := huv
  rw [hvw, Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
  have : Complex.normSq β * Wr = 1 / 2 := by linarith
  calc Complex.normSq β * (Wr * Wr) = (Complex.normSq β * Wr) * Wr := by ring
    _ = Wr / 2 := by rw [this]; ring



/-! ## Products of Pauli operators -/

/-- The word of the product of two single-qubit Paulis. -/
def mw (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

/-- The phase exponent of the product of two single-qubit Paulis. -/
def ph (a b : Fin 4) : ℕ :=
  ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]] a b

lemma pauli1_mul (a b : Fin 4) :
    pauli1 a * pauli1 b = (Complex.I ^ ph a b) • pauli1 (mw a b) := by
  fin_cases a <;> fin_cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply, mw, ph]

lemma pauli1_comm (a b : Fin 4) :
    pauli1 a * pauli1 b = pauli1 b * pauli1 a ∨ pauli1 a * pauli1 b = -(pauli1 b * pauli1 a) := by
  fin_cases a <;> fin_cases b <;>
  first
    | (left; ext x y; cases x <;> cases y <;>
        simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
          Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]; done)
    | (right; ext x y; cases x <;> cases y <;>
        simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
          Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]; done)

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma pauliOp_mul_pauliOp (P R : PauliWord Q) :
    pauliOp P * pauliOp R = (Complex.I ^ ((∑ q, ph (P q) (R q)) % 4)) •
      pauliOp (fun q => mw (P q) (R q)) := by
  rw [pauliOp, pauliOp, tensorOp_mul]
  simp only [pauli1_mul]
  rw [tensorOp_smul, Finset.prod_pow_eq_pow_sum, ← I_pow_mod]
  rfl

lemma pauliGroup_mul {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) :
    g * h ∈ pauliGroup Q := by
  obtain ⟨a, P, rfl⟩ := hg
  obtain ⟨b, R, rfl⟩ := hh
  rw [smul_mul_smul_comm, pauliOp_mul_pauliOp, smul_smul, ← pow_add, ← pow_add, I_pow_mod]
  exact ⟨⟨_, Nat.mod_lt _ (by norm_num)⟩, _, rfl⟩

lemma pauliGroup_smul_I {g : Op Q} (hg : g ∈ pauliGroup Q) (k : ℕ) :
    (Complex.I ^ k) • g ∈ pauliGroup Q := by
  obtain ⟨a, P, rfl⟩ := hg
  rw [smul_smul, ← pow_add, I_pow_mod]
  exact ⟨⟨_, Nat.mod_lt _ (by norm_num)⟩, _, rfl⟩

lemma tensorOp_comm_sign (V W : PauliWord Q) :
    pauliOp V * pauliOp W = pauliOp W * pauliOp V ∨
      pauliOp V * pauliOp W = -(pauliOp W * pauliOp V) := by
  classical
  have h : ∀ q, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      pauli1 (V q) * pauli1 (W q) = e • (pauli1 (W q) * pauli1 (V q)) := by
    intro q
    rcases pauli1_comm (V q) (W q) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  choose e he hmul using h
  have hprod : (∏ q, e q) = 1 ∨ (∏ q, e q) = -1 := by
    induction (Finset.univ : Finset Q) using Finset.induction_on with
    | empty => left; simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      rcases he x with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have key : pauliOp V * pauliOp W = (∏ q, e q) • (pauliOp W * pauliOp V) := by
    rw [pauliOp, pauliOp, tensorOp_mul, tensorOp_mul]
    simp only [hmul]
    rw [tensorOp_smul]
  rcases hprod with h | h
  · left; rw [key, h, one_smul]
  · right; rw [key, h, neg_one_smul]

lemma pauliGroup_comm {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) :
    g * h = h * g ∨ g * h = -(h * g) := by
  obtain ⟨a, P, rfl⟩ := hg
  obtain ⟨b, R, rfl⟩ := hh
  rcases tensorOp_comm_sign P R with h1 | h1
  · left
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, mul_comm (Complex.I ^ (a : ℕ))]
  · right
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, mul_comm (Complex.I ^ (a : ℕ)), smul_neg]


/-! ## Neighbours of a stabilizer state -/

lemma pauliOp_mem (W : PauliWord Q) : pauliOp W ∈ pauliGroup Q :=
  ⟨0, W, by simp⟩

lemma mulVec_ne_zero_of_sq {P : Op Q} (hP : P * P = 1) {v : (Q → Bool) → ℂ} (hv : v ≠ 0) :
    P *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => P *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

lemma op_ne_zero_of_sq {g : Op Q} (hg : g * g = 1) : g ≠ 0 := by
  intro h
  rw [h, zero_mul] at hg
  have := congrFun (congrFun hg (fun _ => false)) (fun _ => false)
  simp at this

lemma comm_all_fix (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (P : Op Q) (hcomm : ∀ g ∈ S, g * P = P * g) :
    P *ᵥ ψ = (star ψ ⬝ᵥ (P *ᵥ ψ)) • ψ := by
  have hPfix : ∀ g ∈ S, g *ᵥ (P *ᵥ ψ) = P *ᵥ ψ := by
    intro g hg
    rw [Matrix.mulVec_mulVec, hcomm g hg, ← Matrix.mulVec_mulVec, hfix g hg]
  have h1 := avgP_fix hS hf _ hPfix
  rw [avgP_apply_eq ψ S hS hf hcard hfix hn] at h1
  exact h1.symm

lemma exists_anti (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q)
    (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) :
    ∃ g₀ ∈ S, g₀ * pauliOp W = -(pauliOp W * g₀) := by
  by_contra h
  push Not at h
  have hcomm : ∀ g ∈ S, g * pauliOp W = pauliOp W * g := by
    intro g hg
    rcases pauliGroup_comm (hS.1 hg) (pauliOp_mem W) with h1 | h1
    · exact h1
    · exact absurd h1 (h g hg)
  have := comm_all_fix ψ S hS hf hcard hfix hn _ hcomm
  rw [horth, zero_smul] at this
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  exact mulVec_ne_zero_of_sq (pauliOp_mul_self W) hψ0 this

lemma I_pow_star_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]


open scoped Classical in
lemma neighbor_stab (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q)
    (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ψ + (Complex.I ^ k) • (pauliOp W *ᵥ ψ))) := by
  set P := pauliOp W with hPdef
  have hP2 : P * P = 1 := pauliOp_mul_self W
  have hPH : Pᴴ = P := pauliOp_conjTranspose W
  have hψψ : star ψ ⬝ᵥ ψ = 1 := dot_self_one ψ hn
  have hPψψ : star (P *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = 1 := by
    rw [← dot_herm P hPH ψ (P *ᵥ ψ), Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec, hψψ]
  obtain ⟨g₀, hg₀S, hg₀a⟩ := exists_anti ψ S hS hf hcard hfix hn W horth
  set lam := Complex.I ^ k with hlam
  obtain ⟨h, hhS, ε, hhP, hlam2⟩ : ∃ h ∈ S, ∃ ε : ℂ, h * P = ε • (P * h) ∧ lam * lam * ε = 1 := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨1, hS.2.1, 1, by simp, ?_⟩
      rw [hlam, ← pow_add, show k + k = 4 * m by omega, pow_mul, Complex.I_pow_four, one_pow,
        one_mul]
    · refine ⟨g₀, hg₀S, -1, by rw [hg₀a, neg_one_smul], ?_⟩
      rw [hlam, ← pow_add, show k + k = 4 * m + 2 by omega, pow_add, pow_mul, Complex.I_pow_four,
        one_pow, one_mul, Complex.I_sq]
      ring
  have hh2 : h * h = 1 := hS.sq hhS
  set Q' := lam • (P * h) with hQ'
  have hQ'mem : Q' ∈ pauliGroup Q := pauliGroup_smul_I (pauliGroup_mul (pauliOp_mem W) (hS.1 hhS)) k
  have hQ'2 : Q' * Q' = 1 := by
    have e : P * h * (P * h) = ε • (1 : Op Q) := by
      calc P * h * (P * h) = P * (h * P) * h := by simp only [mul_assoc]
        _ = P * (ε • (P * h)) * h := by rw [hhP]
        _ = ε • (P * P * (h * h)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
        _ = ε • (1 : Op Q) := by rw [hP2, hh2, one_mul]
    rw [hQ', smul_mul_smul_comm, e, smul_smul, hlam2, one_smul]
  set v := ψ + lam • (P *ᵥ ψ) with hv
  have e1 : Q' *ᵥ ψ = lam • (P *ᵥ ψ) := by
    rw [hQ', Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hfix h hhS]
  have hQ'v : Q' *ᵥ v = v := by
    have e2 : Q' *ᵥ (P *ᵥ ψ) = (lam * ε) • ψ := by
      rw [hQ', Matrix.smul_mulVec, Matrix.mulVec_mulVec, mul_assoc, hhP, Matrix.mul_smul,
        ← mul_assoc, hP2, one_mul, Matrix.smul_mulVec, hfix h hhS, smul_smul]
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, e1, e2, smul_smul, add_comm]
    congr 1
    rw [show lam * (lam * ε) = lam * lam * ε by ring, hlam2, one_smul]
  set C : Set (Op Q) := {g | g ∈ S ∧ g * P = P * g} with hC
  have hCcomm : ∀ g ∈ C, g * Q' = Q' * g := by
    intro g hg
    have hgh : g * h = h * g := (hS.2.2.2.1 g hg.1 h hhS).eq
    rw [hQ', Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← mul_assoc, hg.2, mul_assoc, hgh, mul_assoc]
  have hCfix : ∀ g ∈ C, g *ᵥ v = v := by
    intro g hg
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, hfix g hg.1, Matrix.mulVec_mulVec, hg.2,
      ← Matrix.mulVec_mulVec, hfix g hg.1]
  have hv0 : v ≠ 0 := by
    intro h0
    have : star ψ ⬝ᵥ v = 1 := by
      rw [hv, dotProduct_add, dotProduct_smul, hψψ, horth, smul_zero, add_zero]
    rw [h0, dotProduct_zero] at this
    exact zero_ne_one this
  set S' : Set (Op Q) := C ∪ (fun g => Q' * g) '' C with hS'
  have hCmul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := by
    intro a ha b hb
    refine ⟨hS.2.2.1 _ ha.1 _ hb.1, ?_⟩
    rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc]
  have hCQ : ∀ a ∈ C, Commute a Q' := fun a ha => hCcomm a ha
  have hCC : ∀ a ∈ C, ∀ b ∈ C, Commute a b := fun a ha b hb => hS.2.2.2.1 a ha.1 b hb.1
  have hvv : star v ⬝ᵥ v = 2 := by
    rw [hv]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hψψ, horth, hPψψ, hPP, smul_eq_mul]
    linear_combination I_pow_star_mul k
  have hcc : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  have hcardS : S'.ncard = 2 ^ Fintype.card Q := by
    set Sf := hf.toFinset with hSf
    set Cf := Sf.filter (fun g => g * P = P * g) with hCf
    set Df := Sf.filter (fun g => ¬ (g * P = P * g)) with hDf
    have hsum : Cf.card + Df.card = Sf.card := Finset.card_filter_add_card_filter_not (s := Sf) _
    have hSfc : Sf.card = 2 ^ Fintype.card Q := by
      rw [hSf, ← Set.ncard_eq_toFinset_card S hf, hcard]
    have hg₀2 : g₀ * g₀ = 1 := hS.sq hg₀S
    have hinj : Set.InjOn (fun g => g₀ * g) (↑Cf ∪ ↑Df) := by
      intro a _ b _ hab
      have := congrArg (fun M => g₀ * M) hab
      simp only [← mul_assoc, hg₀2, one_mul] at this
      exact this
    have hCD : Cf.card ≤ Df.card := by
      apply Finset.card_le_card_of_injOn (fun g => g₀ * g)
      · intro g hg
        simp only [hCf, hDf, Finset.coe_filter, Set.mem_setOf_eq, hSf,
          Set.Finite.mem_toFinset] at hg ⊢
        refine ⟨hS.2.2.1 _ hg₀S _ hg.1, ?_⟩
        intro heq
        have e : g₀ * g * P = -(P * (g₀ * g)) := by
          rw [mul_assoc, hg.2, ← mul_assoc, hg₀a, neg_mul, mul_assoc]
        rw [e] at heq
        have hX : P * (g₀ * g) = 0 := by
          have : (2 : ℂ) • (P * (g₀ * g)) = 0 := by
            rw [two_smul]
            nth_rewrite 1 [← heq]
            exact neg_add_cancel _
          exact (smul_eq_zero.mp this).resolve_left two_ne_zero
        have : g₀ * g = 0 := by rw [← one_mul (g₀ * g), ← hP2, mul_assoc, hX, mul_zero]
        exact op_ne_zero_of_sq (hS.sq (hS.2.2.1 _ hg₀S _ hg.1)) this
      · exact hinj.mono Set.subset_union_left
    have hDC : Df.card ≤ Cf.card := by
      apply Finset.card_le_card_of_injOn (fun g => g₀ * g)
      · intro g hg
        simp only [hCf, hDf, Finset.coe_filter, Set.mem_setOf_eq, hSf,
          Set.Finite.mem_toFinset] at hg ⊢
        refine ⟨hS.2.2.1 _ hg₀S _ hg.1, ?_⟩
        have hgP : g * P = -(P * g) :=
          (pauliGroup_comm (hS.1 hg.1) (pauliOp_mem W)).resolve_left hg.2
        rw [mul_assoc, hgP, mul_neg, ← mul_assoc, hg₀a, neg_mul, neg_neg, mul_assoc]
      · exact hinj.mono Set.subset_union_right
    have hS'eq : S' = ↑(Cf ∪ Cf.image (fun g => Q' * g)) := by
      ext x
      simp only [hS', hC, Set.mem_union, Set.mem_setOf_eq, Set.mem_image, Finset.coe_union,
        Finset.coe_image, Finset.coe_filter, hCf, hSf, Set.Finite.mem_toFinset]
    have hdisj : Disjoint Cf (Cf.image (fun g => Q' * g)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨b, hb, hab⟩ := hb
      simp only [hCf, hSf, Finset.mem_filter, Set.Finite.mem_toFinset] at ha hb
      have hQ'S : Q' ∈ S := by
        have : Q' = a * b := by rw [← hab, mul_assoc, hS.sq hb.1, mul_one]
        rw [this]
        exact hS.2.2.1 _ ha.1 _ hb.1
      have h1 : star ψ ⬝ᵥ (Q' *ᵥ ψ) = 1 := by rw [hfix _ hQ'S, hψψ]
      have h2 : star ψ ⬝ᵥ (Q' *ᵥ ψ) = 0 := by rw [e1, dotProduct_smul, horth, smul_zero]
      rw [h1] at h2
      exact one_ne_zero h2
    have himg : (Cf.image (fun g => Q' * g)).card = Cf.card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg (fun M => Q' * M) hab
      simp only [← mul_assoc, hQ'2, one_mul] at this
      exact this
    rw [hS'eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, himg]
    omega
  refine ⟨?_, S', ?_, Or.inl ⟨hS.2.1, by simp⟩, ?_, ?_, ?_, hcardS, ?_⟩
  · have hχχ : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hcc]
      norm_num
    rw [dot_self_real] at hχχ
    simp only [Complex.sq_norm]
    exact_mod_cast hχχ
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · exact hS.1 hg.1
    · exact pauliGroup_mul hQ'mem (hS.1 hg'.1)
  · rintro g (hg | ⟨g', hg', rfl⟩) h' (hh' | ⟨h'', hh'', rfl⟩)
    · exact Or.inl (hCmul g hg h' hh')
    · refine Or.inr ⟨g * h'', hCmul g hg h'' hh'', ?_⟩
      simp only
      rw [← mul_assoc, ← mul_assoc, (hCQ g hg).eq]
    · refine Or.inr ⟨g' * h', hCmul g' hg' h' hh', ?_⟩
      simp only
      rw [mul_assoc]
    · refine Or.inl ?_
      have : Q' * g' * (Q' * h'') = g' * h'' := by
        rw [mul_assoc, ← mul_assoc g', (hCQ g' hg').eq, mul_assoc, ← mul_assoc, hQ'2, one_mul]
      rw [this]
      exact hCmul g' hg' h'' hh''
  · rintro g (hg | ⟨g', hg', rfl⟩) h' (hh' | ⟨h'', hh'', rfl⟩)
    · exact hCC g hg h' hh'
    · exact (hCQ g hg).mul_right (hCC g hg h'' hh'')
    · exact ((hCQ h' hh').symm.mul_left (hCC g' hg' h' hh'))
    · exact ((Commute.refl Q').mul_right (hCQ h'' hh'').symm).mul_left
        ((hCQ g' hg').mul_right (hCC g' hg' h'' hh''))
  · rintro (h1 | ⟨g', hg', he⟩)
    · exact hS.2.2.2.2 h1.1
    · apply hv0
      have h1 : (Q' * g') *ᵥ v = v := by
        rw [← Matrix.mulVec_mulVec, hCfix g' hg', hQ'v]
      simp only at he
      rw [he, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      have : (2 : ℂ) • v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · rw [Matrix.mulVec_smul, hCfix g hg]
    · rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hCfix g' hg', hQ'v]


/-! ## Pauli twirl -/

lemma pauli1_twirl (x a b y : Bool) :
    ∑ c : Fin 4, pauli1 c x a * pauli1 c b y = if x = y ∧ a = b then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases x <;> cases a <;> cases b <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

lemma pauliOp_twirl (x a b y : Q → Bool) :
    ∑ W : PauliWord Q, pauliOp W x a * pauliOp W b y =
      if x = y ∧ a = b then (2 : ℂ) ^ Fintype.card Q else 0 := by
  simp only [pauliOp, tensorOp, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun q c => pauli1 c (x q) (a q) * pauli1 c (b q) (y q))]
  simp only [pauli1_twirl]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have : ∃ q, ¬ (x q = y q ∧ a q = b q) := by
      by_contra h'
      push Not at h'
      exact h ⟨funext fun q => (h' q).1, funext fun q => (h' q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma twirl_matrix (X : Op Q) :
    ∑ W : PauliWord Q, pauliOp W * X * pauliOp W =
      ((2 : ℂ) ^ Fintype.card Q * X.trace) • (1 : Op Q) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : ∀ W : PauliWord Q, ∑ b, (∑ a, pauliOp W x a * X a b) * pauliOp W b y =
      ∑ a, ∑ b, X a b * (pauliOp W x a * pauliOp W b y) := by
    intro W
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ W : PauliWord Q, ∑ b, X a b * (pauliOp W x a * pauliOp W b y) =
      ∑ b, X a b * (if x = y ∧ a = b then (2 : ℂ) ^ Fintype.card Q else 0) := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, pauliOp_twirl]
  simp only [h2]
  by_cases hxy : x = y
  · subst hxy
    simp only [true_and, if_true, Matrix.trace, Matrix.diag, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp [hxy]

lemma twirl_sum (φ ψ : (Q → Bool) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ W : PauliWord Q, Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) =
      (2 : ℝ) ^ Fintype.card Q := by
  set X := vecMulVec ψ (star ψ) with hX
  have key : ∀ W : PauliWord Q, ((Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) : ℝ) : ℂ) =
      star φ ⬝ᵥ ((pauliOp W * X * pauliOp W) *ᵥ φ) := by
    intro W
    have hPH := pauliOp_conjTranspose W
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, vecMulVec_mulVec, op_smul_eq_smul,
      Matrix.mulVec_smul, dotProduct_smul, dot_herm _ hPH ψ φ, dot_conj φ (pauliOp W *ᵥ ψ),
      Complex.normSq_eq_conj_mul_self, smul_eq_mul, Complex.star_def]
  have htr : X.trace = 1 := by
    rw [hX, Matrix.trace, ← hψ]
    simp only [Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h2 : ((∑ W : PauliWord Q, Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) : ℝ) : ℂ) =
      (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) := by
    push_cast
    simp only [key]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, twirl_matrix, htr, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hφ, smul_eq_mul]
    ring
  exact_mod_cast h2


/-! ## The computational basis state and finiteness -/

/-- `Z`-type Pauli words. -/
def zw (b : Q → Bool) : PauliWord Q := fun q => if b q then 3 else 0

lemma pauliOp_zw_mul (b c : Q → Bool) :
    pauliOp (zw b) * pauliOp (zw c) = pauliOp (zw (fun q => xor (b q) (c q))) := by
  rw [pauliOp, pauliOp, pauliOp, tensorOp_mul]
  congr 1
  funext q
  simp only [zw]
  by_cases hb : b q <;> by_cases hc : c q <;> simp [hb, hc, pauli1_zero, pauli1_mul_self]

/-- The all-zeros basis state. -/
def e0 : (Q → Bool) → ℂ := fun x => if x = (fun _ => false) then 1 else 0

lemma pauliOp_zw_e0 (b : Q → Bool) : pauliOp (zw b) *ᵥ (e0 : (Q → Bool) → ℂ) = e0 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [pauliOp, tensorOp, Matrix.of_apply, zw]
  by_cases hx : x = fun _ => false
  · subst hx
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro q _
    by_cases hb : b q <;> simp [hb, pauli1, QAlgorithms.pauliZ]
  · rw [if_neg hx]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ false := by
      by_contra h
      push Not at h
      exact hx (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    have : x q = true := by simpa using hq
    by_cases hb : b q <;> simp [hb, this, pauli1, QAlgorithms.pauliZ]

lemma e0_stab : IsStabilizerState (e0 : (Q → Bool) → ℂ) := by
  classical
  have hzw0 : zw (fun _ : Q => false) = 0 := by
    funext q
    simp [zw]
  have hinj : Function.Injective (fun b : Q → Bool => pauliOp (zw b)) := by
    intro b c hbc
    simp only at hbc
    have h1 := trace_pauliOp_mul (zw b) (zw c)
    rw [← hbc, pauliOp_mul_self, trace_one_Q] at h1
    have h2 : zw b = zw c := by
      by_contra hne
      rw [if_neg hne] at h1
      exact pow_ne_zero _ two_ne_zero h1
    funext q
    have := congrFun h2 q
    simp only [zw] at this
    by_cases hb : b q <;> by_cases hc : c q <;> simp_all
  refine ⟨?_, Set.range (fun b : Q → Bool => pauliOp (zw b)), ?_, ⟨fun _ => false, ?_⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [e0]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · rintro _ ⟨b, rfl⟩
    exact pauliOp_mem _
  · simp only [hzw0, pauliOp_zero]
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨_, (pauliOp_zw_mul b c).symm⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    show pauliOp (zw b) * pauliOp (zw c) = pauliOp (zw c) * pauliOp (zw b)
    rw [pauliOp_zw_mul, pauliOp_zw_mul]
    congr 2
    funext q
    exact Bool.xor_comm _ _
  · rintro ⟨b, hb⟩
    have := congrFun (congrFun hb (fun _ => false)) (fun _ => false)
    simp only [pauliOp, tensorOp, Matrix.of_apply, zw, Matrix.neg_apply, Matrix.one_apply_eq] at this
    have h1 : ∏ q, pauli1 (if b q then 3 else 0) false false = 1 := by
      apply Finset.prod_eq_one
      intro q _
      by_cases hb : b q <;> simp [hb, pauli1, QAlgorithms.pauliZ]
    rw [h1] at this
    norm_num at this
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool]
  · rintro _ ⟨b, rfl⟩
    exact pauliOp_zw_e0 b

lemma stabProj_finite' : {X : Op Q | ∃ ψ, IsStabilizerState ψ ∧ X = proj ψ}.Finite := by
  classical
  let f : Set (Op Q) → Op Q := fun S => if h : S.Finite then avgP S h else 0
  apply ((pauliGroup_finite Q).finite_subsets.image f).subset
  rintro X ⟨ψ, ⟨hn, S, hs, h1, hm, hc, hneg, hcard, hfix⟩, rfl⟩
  have hG : SG S := ⟨hs, h1, hm, hc, hneg⟩
  refine ⟨S, hs, ?_⟩
  simp only [f, dif_pos hG.finite]
  exact (proj_eq_avgP ψ S hG hG.finite hcard hfix hn).symm

/-- Either `⟨ψ|P|ψ⟩ = 0`, or `Pψ = μψ` with `|μ| = 1`. -/
lemma pauli_dichotomy (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q) :
    star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0 ∨
      (pauliOp W *ᵥ ψ = (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) • ψ ∧
        Complex.normSq (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) = 1) := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := dot_self_one ψ hn
  have hPH := pauliOp_conjTranspose W
  by_cases hanti : ∃ g ∈ S, g * pauliOp W = -(pauliOp W * g)
  · left
    obtain ⟨g, hg, hga⟩ := hanti
    have h1 : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = -(star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) := by
      calc star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = star (g *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ (g *ᵥ ψ)) := by
            rw [hfix g hg]
        _ = star ψ ⬝ᵥ (g *ᵥ (pauliOp W *ᵥ (g *ᵥ ψ))) := by rw [dot_herm g (hS.herm hg)]
        _ = star ψ ⬝ᵥ ((g * pauliOp W * g) *ᵥ ψ) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = -(star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) := by
            rw [hga, neg_mul, mul_assoc, hS.sq hg, mul_one, Matrix.neg_mulVec, dotProduct_neg]
    have : (2 : ℂ) * (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · right
    push Not at hanti
    have hcomm : ∀ g ∈ S, g * pauliOp W = pauliOp W * g := by
      intro g hg
      exact (pauliGroup_comm (hS.1 hg) (pauliOp_mem W)).resolve_right (hanti g hg)
    have hμ := comm_all_fix ψ S hS hf hcard hfix hn _ hcomm
    refine ⟨hμ, ?_⟩
    have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
      rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
        Matrix.one_mulVec, hψψ]
    set μ := star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)
    rw [hμ, star_smul, smul_dotProduct, dotProduct_smul, hψψ, smul_eq_mul, smul_eq_mul,
      mul_one] at hPP
    have : ((Complex.normSq μ : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hPP]
    exact_mod_cast this


/-! ## Overlap computations for neighbours -/

lemma ovl_proj_comm (a b : (Q → Bool) → ℂ) : ovl (proj a) (proj b) = ovl (proj b) (proj a) := by
  rw [ovl_proj, ovl_proj, dot_conj a b, Complex.star_def, Complex.normSq_conj]

lemma proj_eq_of_full (φ ψ : (Q → Bool) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1)
    (h1 : Complex.normSq (star ψ ⬝ᵥ φ) = 1) : proj φ = proj ψ := by
  set α := star ψ ⬝ᵥ φ with hα
  have hαα : star α * α = 1 := by
    have : ((Complex.normSq α : ℝ) : ℂ) = 1 := by rw [h1]; simp
    rw [Complex.normSq_eq_conj_mul_self] at this
    rw [Complex.star_def]
    exact this
  have hφψ : star φ ⬝ᵥ ψ = star α := by rw [hα, dot_conj]
  set r := φ - α • ψ with hr
  have hrr : star r ⬝ᵥ r = 0 := by
    rw [hr]
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hφ, hψ, hφψ, smul_eq_mul]
    rw [← hα]
    linear_combination (1 - star α * α) * 0 + hαα * 0 - hαα + hαα * 0
  have hr0 : r = 0 := by
    by_contra h
    exact vnorm_ne r h hrr
  have hφeq : φ = α • ψ := by
    have : φ - α • ψ = 0 := hr0
    exact sub_eq_zero.mp this
  rw [hφeq]
  ext x y
  simp only [proj, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_smul, Pi.star_apply]
  calc α * ψ x * (star α * star (ψ y)) = (star α * α) * (ψ x * star (ψ y)) := by ring
    _ = ψ x * star (ψ y) := by rw [hαα, one_mul]

section nb
variable (ψ : (Q → Bool) → ℂ) (W : PauliWord Q)

/-- The neighbour `(ψ + i^k Pψ)/√2`. -/
noncomputable def nbr (k : ℕ) : (Q → Bool) → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ψ + (Complex.I ^ k) • (pauliOp W *ᵥ ψ))

lemma csq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma normSq_c : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  have h := csq
  rw [Complex.star_def] at h
  have : ((Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, h]
    push_cast
    ring
  exact_mod_cast this

variable {ψ W}

lemma nbr_ovl_base (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj ψ) (proj (nbr ψ W k)) = 1 / 2 := by
  rw [ovl_proj, nbr, dotProduct_smul, dotProduct_add, dotProduct_smul, hψ, horth, smul_zero,
    add_zero, smul_eq_mul, mul_one, normSq_c]

lemma nbr_ovl_pair (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj (nbr ψ W k)) (proj (nbr ψ W (k + 1))) = 1 / 2 := by
  have hPH := pauliOp_conjTranspose W
  have hPψψ : star (pauliOp W *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
    rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
      Matrix.one_mulVec, hψ]
  have e : star (nbr ψ W k) ⬝ᵥ nbr ψ W (k + 1) =
      (1 / 2 : ℂ) * (1 + Complex.I) := by
    simp only [nbr, star_smul, smul_dotProduct, dotProduct_smul, star_add, add_dotProduct,
      dotProduct_add, hψ, horth, hPψψ, hPP, smul_eq_mul]
    have hk : star (Complex.I ^ k) * Complex.I ^ (k + 1) = Complex.I := by
      rw [pow_succ, ← mul_assoc, I_pow_star_mul, one_mul]
    rw [mul_comm (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) _] 
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * hk +
      (1 + Complex.I) * (by rw [mul_comm]; exact csq :
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2)
  rw [ovl_proj, e, Complex.normSq_mul]
  simp [Complex.normSq_apply]
  norm_num

lemma nbr_F (φ : (Q → Bool) → ℂ) (k : ℕ) :
    Complex.normSq (star φ ⬝ᵥ nbr ψ W k) =
      (Complex.normSq (star φ ⬝ᵥ ψ) + Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ))) / 2 +
        (Complex.I ^ k * (star (star φ ⬝ᵥ ψ) * (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)))).re := by
  set a := star φ ⬝ᵥ ψ
  set b := star φ ⬝ᵥ (pauliOp W *ᵥ ψ)
  have e : star φ ⬝ᵥ nbr ψ W k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a + Complex.I ^ k * b) := by
    simp only [nbr, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rfl
  rw [e, Complex.normSq_mul, normSq_c, Complex.normSq_add, Complex.normSq_mul]
  have hI : Complex.normSq (Complex.I ^ k) = 1 := by
    rw [map_pow, Complex.normSq_I, one_pow]
  rw [hI, one_mul]
  have hre : (a * (starRingEnd ℂ) (Complex.I ^ k * b)).re =
      (Complex.I ^ k * (star a * b)).re := by
    rw [← Complex.conj_re]
    congr 1
    simp only [map_mul, Complex.conj_conj, Complex.star_def]
    ring
  rw [hre]
  ring

lemma nbr_ovl_flip (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj (pauliOp W *ᵥ ψ)) (proj (nbr ψ W k)) = 1 / 2 := by
  have hPH := pauliOp_conjTranspose W
  have hPψψ : star (pauliOp W *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
    rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
      Matrix.one_mulVec, hψ]
  rw [ovl_proj, nbr, dotProduct_smul, dotProduct_add, dotProduct_smul, hPψψ, hPP, smul_eq_mul,
    smul_eq_mul, mul_one, zero_add, Complex.normSq_mul, normSq_c, map_pow, Complex.normSq_I,
    one_pow, mul_one]

lemma nbr_four (k : ℕ) : nbr ψ W (k + 4) = nbr ψ W k := by
  simp only [nbr, pow_add, Complex.I_pow_four, mul_one]

end nb


end ovlsec

/-! ## Part (3): pure magic states are detected -/

lemma part3 {n : ℕ} (φ : Ket n) (hφ : IsUnitKet φ) (hns : proj φ ∉ STAB) :
    TriangleDetected (proj φ) := by
  classical
  have hφφ : star φ ⬝ᵥ φ = 1 := dot_self_one φ hφ
  obtain ⟨X₁, ⟨ψ₁, hψ₁, rfl⟩, hmax⟩ := Set.exists_max_image
    {X : Op (Fin n) | ∃ ψ, IsStabilizerState ψ ∧ X = proj ψ} (fun X => ovl (proj φ) X)
    stabProj_finite' ⟨proj e0, e0, e0_stab, rfl⟩
  have hmax' : ∀ χ, IsStabilizerState χ →
      Complex.normSq (star φ ⬝ᵥ χ) ≤ Complex.normSq (star φ ⬝ᵥ ψ₁) := by
    intro χ hχ
    have := hmax (proj χ) ⟨χ, hχ, rfl⟩
    simp only [ovl_proj] at this
    exact this
  have hψ₁' := hψ₁
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := hψ₁'
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hf1 := hG1.finite
  have hψψ : star ψ₁ ⬝ᵥ ψ₁ = 1 := dot_self_one ψ₁ hn1
  obtain ⟨W, horth, hb⟩ : ∃ W : PauliWord (Fin n), star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁) = 0 ∧
      star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    set A := Complex.normSq (star φ ⬝ᵥ ψ₁) with hAdef
    have hterm : ∀ W : PauliWord (Fin n), Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) =
        A * Complex.normSq (star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) := by
      intro W
      rcases pauli_dichotomy ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W with h0 | ⟨hμ, hμ1⟩
      · rw [hcon W h0, h0]
        simp
      · rw [hμ1, mul_one, hμ, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, hμ1, one_mul]
    have h1 := twirl_sum φ ψ₁ hφφ hψψ
    have h2 := twirl_sum ψ₁ ψ₁ hψψ hψψ
    simp only [hterm] at h1
    rw [← Finset.mul_sum, h2] at h1
    have hA : A = 1 := by
      have h2pos : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
      have : (A - 1) * 2 ^ Fintype.card (Fin n) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    apply hns
    have := proj_eq_of_full φ ψ₁ hφφ hψψ (by
      rw [dot_conj, Complex.star_def, Complex.normSq_conj]
      exact hA)
    rw [this]
    exact subset_convexHull ℝ _ ⟨ψ₁, hψ₁, rfl⟩
  set a := star φ ⬝ᵥ ψ₁ with ha
  set b := star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁) with hbdef
  set z := star a * b with hz
  have hstab : ∀ k, IsStabilizerState (nbr ψ₁ W k) := fun k =>
    neighbor_stab ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W horth k
  have hF : ∀ k, Complex.normSq (star φ ⬝ᵥ nbr ψ₁ W k) =
      (Complex.normSq a + Complex.normSq b) / 2 + (Complex.I ^ k * z).re := fun k => nbr_F φ k
  have hle : ∀ k, (Complex.normSq a + Complex.normSq b) / 2 + (Complex.I ^ k * z).re ≤
      Complex.normSq a := fun k => (hF k) ▸ hmax' _ (hstab k)
  have hz0 : (Complex.I ^ 0 * z).re = z.re := by simp
  have hz1 : (Complex.I ^ 1 * z).re = -z.im := by simp
  have hz2 : (Complex.I ^ 2 * z).re = -z.re := by simp
  have hz3 : (Complex.I ^ 3 * z).re = z.im := by
    rw [pow_succ, Complex.I_sq]
    simp
  have hz4 : (Complex.I ^ 4 * z).re = z.re := by
    rw [Complex.I_pow_four]
    simp
  have hzn : z.re * z.re + z.im * z.im = Complex.normSq a * Complex.normSq b := by
    rw [← Complex.normSq_apply, hz, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  have hB : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have key : |z.re| + |z.im| > Complex.normSq b := by
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have h3 := hle 3
    rw [hz0] at h0
    rw [hz1] at h1
    rw [hz2] at h2
    rw [hz3] at h3
    set x := z.re
    set y := z.im
    set A := Complex.normSq a
    set B := Complex.normSq b
    have hs : A ≥ B + (|x| + |y|) := by
      rcases abs_cases x with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;> rcases abs_cases y with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
        rw [hx1, hy1] <;> linarith
    have hsq : (|x| + |y|) * (|x| + |y|) ≥ x * x + y * y := by
      have h1 : |x| * |x| = x * x := by rw [← abs_mul, abs_mul_self]
      have h2 : |y| * |y| = y * y := by rw [← abs_mul, abs_mul_self]
      nlinarith [abs_nonneg x, abs_nonneg y]
    by_contra hcon
    push Not at hcon
    have hs0 : 0 ≤ |x| + |y| := by positivity
    nlinarith
  rcases le_or_gt 0 z.re with hx | hx <;> rcases le_or_gt 0 z.im with hy | hy
  · refine ⟨ψ₁, nbr ψ₁ W 1, nbr ψ₁ W (1 + 1), ⟨hψ₁, hstab 1, hstab (1 + 1),
      nbr_ovl_base hψψ horth 1, nbr_ovl_pair hψψ horth 1, nbr_ovl_base hψψ horth (1 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz1, show 1 + 1 = 2 by rfl, hz2]
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 2, nbr ψ₁ W (2 + 1), ⟨hψ₁, hstab 2, hstab (2 + 1),
      nbr_ovl_base hψψ horth 2, nbr_ovl_pair hψψ horth 2, nbr_ovl_base hψψ horth (2 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz2, show 2 + 1 = 3 by rfl, hz3]
    rw [abs_of_nonneg hx, abs_of_neg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 0, nbr ψ₁ W (0 + 1), ⟨hψ₁, hstab 0, hstab (0 + 1),
      nbr_ovl_base hψψ horth 0, nbr_ovl_pair hψψ horth 0, nbr_ovl_base hψψ horth (0 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz0, show 0 + 1 = 1 by rfl, hz1]
    rw [abs_of_neg hx, abs_of_nonneg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 3, nbr ψ₁ W (3 + 1), ⟨hψ₁, hstab 3, hstab (3 + 1),
      nbr_ovl_base hψψ horth 3, nbr_ovl_pair hψψ horth 3, nbr_ovl_base hψψ horth (3 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz3, show 3 + 1 = 4 by rfl, hz4]
    rw [abs_of_neg hx, abs_of_neg hy] at key
    linarith

open scoped Classical in
lemma lem1 {n : ℕ} (ψ₁ ψ₂ φ : Ket n) (h₁ : IsStabilizerState ψ₁)
    (h₂ : IsStabilizerState ψ₂) (hφ : IsStabilizerState φ)
    (h12 : ovl (proj ψ₁) (proj ψ₂) = 1 / 2)
    (h1φ : ovl (proj ψ₁) (proj φ) ≠ 0) (h2φ : ovl (proj ψ₂) (proj φ) ≠ 0) :
    ovl (proj ψ₁) (proj φ) / ovl (proj ψ₂) (proj φ) ∈ ({1 / 2, 1, 2} : Set ℝ) := by
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := h₁
  obtain ⟨hn2, S₂, hs2, h12', hm2, hc2, hneg2, hcard2, hfix2⟩ := h₂
  obtain ⟨hnT, T, hsT, h1T, hmT, hcT, hnegT, hcardT, hfixT⟩ := hφ
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hG2 : SG S₂ := ⟨hs2, h12', hm2, hc2, hneg2⟩
  have hGT : SG T := ⟨hsT, h1T, hmT, hcT, hnegT⟩
  have hf1 := hG1.finite
  have hf2 := hG2.finite
  have hfT := hGT.finite
  have hov12 := ovl_formula ψ₁ ψ₂ S₁ S₂ hG1 hG2 hf1 hf2 hcard1 hcard2 hfix1 hfix2 hn1 hn2
  have hov1 := ovl_formula ψ₁ φ S₁ T hG1 hGT hf1 hfT hcard1 hcardT hfix1 hfixT hn1 hnT
  have hov2 := ovl_formula ψ₂ φ S₂ T hG2 hGT hf2 hfT hcard2 hcardT hfix2 hfixT hn2 hnT
  have hne12 : ovl (proj ψ₁) (proj ψ₂) ≠ 0 := by rw [h12]; norm_num
  have hz : ∀ (ψ χ : Ket n) (A B : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      (∀ g ∈ A, g *ᵥ ψ = ψ) → (∀ g ∈ B, g *ᵥ χ = χ) → ovl (proj ψ) (proj χ) ≠ 0 →
      (hfA.toFinset.filter (fun g => -g ∈ B)).card = 0 := by
    intro ψ χ A B hA hfA hfa hfb hne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg
    exact neg_not_mem ψ χ A B hA hfa hfb hne g ((Set.Finite.mem_toFinset hfA).mp hg)
  rw [hz ψ₁ ψ₂ S₁ S₂ hG1 hf1 hfix1 hfix2 hne12, Nat.cast_zero, sub_zero] at hov12
  rw [hz ψ₁ φ S₁ T hG1 hf1 hfix1 hfixT h1φ, Nat.cast_zero, sub_zero] at hov1
  rw [hz ψ₂ φ S₂ T hG2 hf2 hfix2 hfixT h2φ, Nat.cast_zero, sub_zero] at hov2
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcS1 : hf1.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₁ hf1, hcard1, hN]
  have hcS2 : hf2.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₂ hf2, hcard2, hN]
  have hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card := by
    rw [h12, hN] at hov12
    have h2 : ((2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov12
      linarith
    rw [hcS1]
    exact_mod_cast h2
  have hsame : (hf2.toFinset.filter (fun g => g ∈ S₁)) = (hf1.toFinset.filter (fun g => g ∈ S₂)) := by
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    tauto
  have hB' : 2 * (hf2.toFinset.filter (fun g => g ∈ S₁)).card = hf2.toFinset.card := by
    rw [hsame, hB, hcS1, hcS2]
  have hx := index_two hG1 hG2 hGT hf1 hB
  have hy := index_two hG2 hG1 hGT hf2 hB'
  have hsub1 : (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card ≤
      (hf2.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hsub2 : (hf2.toFinset.filter (fun g => g ∈ S₁ ∧ g ∈ T)).card ≤
      (hf1.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hpow : ∀ (A : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      ∃ j : ℕ, (hfA.toFinset.filter (fun g => g ∈ T)).card = 2 ^ j := by
    intro A hA hfA
    obtain ⟨j, hj⟩ := card_pow_two (inter_SG hA hGT) (hfA.inter_of_left T)
    refine ⟨j, ?_⟩
    rw [← hj]
    congr 1
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  obtain ⟨a, ha⟩ := hpow S₁ hG1 hf1
  obtain ⟨b, hb⟩ := hpow S₂ hG2 hf2
  rw [ha] at hov1 hx hsub2
  rw [hb] at hov2 hy hsub1
  have hab1 : 2 ^ a ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have hab2 : 2 ^ b ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
  have hle1 : a ≤ b + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab1
  have hle2 : b ≤ a + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab2
  rw [hov1, hov2]
  have h2n : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : ((2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n) /
      (((2 ^ b : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n)) = (2 : ℝ) ^ a / (2 : ℝ) ^ b := by
    push_cast
    field_simp
  rw [e]
  rcases (show a = b + 1 ∨ a = b ∨ b = a + 1 by omega) with h | h | h
  · subst h
    right; right
    rw [pow_succ]
    field_simp
    exact Set.mem_singleton _
  · subst h
    right; left
    field_simp
  · subst h
    left
    rw [pow_succ]
    field_simp

open scoped Classical in
lemma lem2 {n : ℕ} (ψ : Fin 3 → Ket n) (φ : Ket n)
    (hψ : ∀ i, IsStabilizerState (ψ i)) (hφ : IsStabilizerState φ)
    (hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : ovl (proj (ψ i)) (proj φ) = 0) :
    ovl (proj (ψ j)) (proj φ) = ovl (proj (ψ k)) (proj φ) := by
  choose hn S hsub h1 hmul hcomm hneg hcard hfix using hψ
  have hG : ∀ a, SG (S a) := fun a => ⟨hsub a, h1 a, hmul a, hcomm a, hneg a⟩
  have hf : ∀ a, (S a).Finite := fun a => (hG a).finite
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hno : ∀ a b, a ≠ b → ∀ g ∈ S a, -g ∉ S b := fun a b hab =>
    neg_not_mem (ψ a) (ψ b) (S a) (S b) (hG a) (hfix a) (hfix b) (by rw [hnn a b hab]; norm_num)
  have hcardf : ∀ a, (hf a).toFinset.card = 2 ^ n := by
    intro a
    rw [← Set.ncard_eq_toFinset_card (S a) (hf a), hcard a, hN]
  have hpair : ∀ a b, a ≠ b →
      2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card = (hf a).toFinset.card := by
    intro a b hab
    have hov := ovl_formula (ψ a) (ψ b) (S a) (S b) (hG a) (hG b) (hf a) (hf b) (hcard a)
      (hcard b) (hfix a) (hfix b) (hn a) (hn b)
    have hz : ((hf a).toFinset.filter (fun g => -g ∈ S b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      exact hno a b hab g ((Set.Finite.mem_toFinset (hf a)).mp hg)
    rw [hz, Nat.cast_zero, sub_zero, hnn a b hab, hN] at hov
    have h2 : ((2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card : ℕ) : ℝ) =
        ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov
      linarith
    rw [hcardf a]
    exact_mod_cast h2
  -- `S j ∩ S k ⊆ S i`
  have hGsub : ∀ x ∈ S j, x ∈ S k → x ∈ S i :=
    inter_sub (ψ j) (ψ i) (hG j) (hG i) (hG k) (hf j) (hf i) (hcard j) (hfix j) (hn j)
      (hpair j i hij.symm) (hpair j k hjk) (hpair i k hik) (by rw [hcardf, hcardf])
      (hno j i hij.symm)
  -- the two-dimensional space fixed by `S j ∩ S k`
  set G := S j ∩ S k with hGdef
  have hGSG : SG G := inter_SG (hG j) (hG k)
  have hfG : G.Finite := (hf j).inter_of_left (S k)
  have hGcard : 2 * hfG.toFinset.card = 2 ^ n := by
    have e : hfG.toFinset = (hf j).toFinset.filter (fun g => g ∈ S k) := by
      ext g
      simp only [hGdef, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
    rw [e, hpair j k hjk, hcardf]
  set P := avgP G hfG with hP
  set V := LinearMap.range (Matrix.toLin' P) with hV
  have hVdim : Module.finrank ℂ V = 2 := by
    have h := avgP_finrank hGSG hfG
    rw [hN] at h
    have hc : (hfG.toFinset.card : ℂ) ≠ 0 := card_ne_zero_of_SG hGSG hfG
    have h2 : (Module.finrank ℂ V : ℂ) * (hfG.toFinset.card : ℂ) = (2 : ℂ) ^ n := by
      rw [h]
      field_simp
    have h3 : Module.finrank ℂ V * hfG.toFinset.card = 2 ^ n := by exact_mod_cast h2
    have h4 : 0 < hfG.toFinset.card := by
      rcases Nat.eq_zero_or_pos hfG.toFinset.card with h0 | h0
      · exfalso
        apply hc
        rw [h0]
        simp
      · exact h0
    nlinarith
  have hmem : ∀ a, (∀ g ∈ G, g *ᵥ ψ a = ψ a) → ψ a ∈ V := by
    intro a ha
    exact ⟨ψ a, by rw [Matrix.toLin'_apply, avgP_fix hGSG hfG (ψ a) ha]⟩
  have hiV : ψ i ∈ V := hmem i (fun g hg => hfix i g (hGsub g hg.1 hg.2))
  have hjV : ψ j ∈ V := hmem j (fun g hg => hfix j g hg.1)
  have hkV : ψ k ∈ V := hmem k (fun g hg => hfix k g hg.2)
  have hPherm : Pᴴ = P := avgP_herm hGSG hfG
  set w := P *ᵥ φ with hw
  have hwV : w ∈ V := ⟨φ, by rw [Matrix.toLin'_apply]⟩
  have hfixG : ∀ a, ψ a ∈ V → P *ᵥ ψ a = ψ a := by
    intro a ha
    obtain ⟨v, hv⟩ := ha
    rw [Matrix.toLin'_apply] at hv
    rw [← hv, Matrix.mulVec_mulVec, avgP_idem hGSG hfG]
  have hdot : ∀ a, ψ a ∈ V → star (ψ a) ⬝ᵥ w = star (ψ a) ⬝ᵥ φ := by
    intro a ha
    rw [hw, dot_herm P hPherm, hfixG a ha]
  have hiw : star (ψ i) ⬝ᵥ w = 0 := by
    rw [hdot i hiV]
    rw [ovl_proj] at h0
    exact Complex.normSq_eq_zero.mp h0
  have key : ∀ a, a ≠ i → ψ a ∈ V →
      ovl (proj (ψ a)) (proj φ) = (∑ x, Complex.normSq (w x)) / 2 := by
    intro a ha haV
    rw [ovl_proj, ← hdot a haV]
    have huv : Complex.normSq (star (ψ i) ⬝ᵥ ψ a) = 1 / 2 := by
      rw [← ovl_proj]
      exact hnn i a (Ne.symm ha)
    exact two_dim V hVdim (ψ i) (ψ a) w hiV haV hwV (dot_self_one _ (hn i))
      (dot_self_one _ (hn a)) huv hiw
  rw [key j hij.symm hjV, key k hik.symm hkV]

lemma triangle_ineq_pure {n : ℕ} (ψ₁ ψ₂ ψ₃ : Ket n) (hT : IsNNTriple ψ₁ ψ₂ ψ₃) (φ : Ket n)
    (hφ : IsStabilizerState φ) :
    ovl (proj φ) (proj ψ₁) ≤ ovl (proj φ) (proj ψ₂) + ovl (proj φ) (proj ψ₃) := by
  obtain ⟨h1, h2, h3, h12, h23, h13⟩ := hT
  rw [ovl_proj_comm φ ψ₁, ovl_proj_comm φ ψ₂, ovl_proj_comm φ ψ₃]
  have hnn0 : ∀ a b : (Fin n → Bool) → ℂ, 0 ≤ ovl (proj a) (proj b) := by
    intro a b
    rw [ovl_proj]
    exact Complex.normSq_nonneg _
  set ψ : Fin 3 → Ket n := ![ψ₁, ψ₂, ψ₃] with hψdef
  have hψs : ∀ i, IsStabilizerState (ψ i) := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      first
        | exact absurd rfl hij
        | exact h12
        | exact h23
        | exact h13
        | (rw [ovl_proj_comm]; exact h12)
        | (rw [ovl_proj_comm]; exact h23)
        | (rw [ovl_proj_comm]; exact h13)
  by_cases hF1 : ovl (proj ψ₁) (proj φ) = 0
  · rw [hF1]
    exact add_nonneg (hnn0 _ _) (hnn0 _ _)
  by_cases hF2 : ovl (proj ψ₂) (proj φ) = 0
  · have := lem2 ψ φ hψs hφ hnn 1 0 2 (by decide) (by decide) (by decide) hF2
    simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [hF2, this, zero_add]
  by_cases hF3 : ovl (proj ψ₃) (proj φ) = 0
  · have := lem2 ψ φ hψs hφ hnn 2 0 1 (by decide) (by decide) (by decide) hF3
    simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [hF3, this, add_zero]
  have r2 := lem1 ψ₁ ψ₂ φ h1 h2 hφ h12 hF1 hF2
  have r3 := lem1 ψ₁ ψ₃ φ h1 h3 hφ h13 hF1 hF3
  have p2 : 0 < ovl (proj ψ₂) (proj φ) := lt_of_le_of_ne (hnn0 _ _) (Ne.symm hF2)
  have p3 : 0 < ovl (proj ψ₃) (proj φ) := lt_of_le_of_ne (hnn0 _ _) (Ne.symm hF3)
  have b2 : ovl (proj ψ₁) (proj φ) ≤ 2 * ovl (proj ψ₂) (proj φ) := by
    rcases r2 with h | h | h <;> (try simp only [Set.mem_singleton_iff] at h) <;>
      rw [div_eq_iff p2.ne'] at h <;> linarith
  have b3 : ovl (proj ψ₁) (proj φ) ≤ 2 * ovl (proj ψ₃) (proj φ) := by
    rcases r3 with h | h | h <;> (try simp only [Set.mem_singleton_iff] at h) <;>
      rw [div_eq_iff p3.ne'] at h <;> linarith
  linarith

lemma ovl_smul_add {n : ℕ} (a b : ℝ) (ρ₁ ρ₂ X : Mat n) :
    ovl (a • ρ₁ + b • ρ₂) X = a * ovl ρ₁ X + b * ovl ρ₂ X := by
  simp only [ovl, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]

lemma part1 {n : ℕ} (ρ : Mat n) (hdet : TriangleDetected ρ) : ρ ∉ STAB := by
  intro hρ
  obtain ⟨ψ₁, ψ₂, ψ₃, hT, hgt⟩ := hdet
  have hsub : STAB ⊆ {ρ : Mat n | ovl ρ (proj ψ₁) ≤ ovl ρ (proj ψ₂) + ovl ρ (proj ψ₃)} := by
    apply convexHull_min
    · rintro _ ⟨φ, hφ, rfl⟩
      exact triangle_ineq_pure ψ₁ ψ₂ ψ₃ hT φ hφ
    · intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
      simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
      rw [ovl_smul_add, ovl_smul_add, ovl_smul_add]
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have := hsub hρ
  simp only [Set.mem_setOf_eq] at this
  linarith

/-! ## Part (2): single-qubit states -/

lemma pauli_image_stab {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ)
    (hψ : IsStabilizerState ψ) (W : PauliWord Q) : IsStabilizerState (pauliOp W *ᵥ ψ) := by
  obtain ⟨hn, S, hs, h1, hm, hc, hneg, hcard, hfix⟩ := hψ
  have hG : SG S := ⟨hs, h1, hm, hc, hneg⟩
  set P := pauliOp W with hPdef
  have hP2 : P * P = 1 := pauliOp_mul_self W
  have hPH : Pᴴ = P := pauliOp_conjTranspose W
  have hinj : Function.Injective (fun g : Op Q => P * g * P) := by
    intro g h hgh
    have := congrArg (fun M => P * M * P) hgh
    simp only [← mul_assoc, hP2, one_mul] at this
    simp only [mul_assoc, hP2, mul_one] at this
    exact this
  refine ⟨?_, (fun g => P * g * P) '' S, ?_, ⟨1, h1, by simp [hP2]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hψψ := dot_self_one ψ hn
    have hPP : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = 1 := by
      rw [← dot_herm _ hPH ψ (P *ᵥ ψ), Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec, hψψ]
    rw [dot_self_real] at hPP
    simp only [Complex.sq_norm]
    exact_mod_cast hPP
  · rintro _ ⟨g, hg, rfl⟩
    exact pauliGroup_mul (pauliGroup_mul (pauliOp_mem W) (hs hg)) (pauliOp_mem W)
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g * h, hm g hg h hh, ?_⟩
    simp only
    calc P * (g * h) * P = P * g * (P * P) * h * P := by rw [hP2]; simp only [mul_one, mul_assoc]
      _ = P * g * P * (P * h * P) := by simp only [mul_assoc]
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    have hgh : g * h = h * g := (hc g hg h hh).eq
    show P * g * P * (P * h * P) = P * h * P * (P * g * P)
    calc P * g * P * (P * h * P) = P * (g * h) * P := by
          simp only [mul_assoc]; rw [← mul_assoc P P, hP2, one_mul]
      _ = P * (h * g) * P := by rw [hgh]
      _ = P * h * P * (P * g * P) := by
          simp only [mul_assoc]; rw [← mul_assoc P P, hP2, one_mul]
  · rintro ⟨g, hg, he⟩
    simp only at he
    apply hneg
    have hg' : g = P * (P * g * P) * P := by
      simp only [← mul_assoc, hP2, one_mul]
      simp only [mul_assoc, hP2, mul_one]
    rw [he, mul_neg, mul_one, neg_mul, hP2] at hg'
    rw [← hg']
    exact hg
  · rw [Set.ncard_image_of_injective S hinj, hcard]
  · rintro _ ⟨g, hg, rfl⟩
    rw [Matrix.mulVec_mulVec, mul_assoc, mul_assoc, hP2, mul_one, ← Matrix.mulVec_mulVec,
      hfix g hg]

def x0 : Fin 1 → Bool := fun _ => false
def x1 : Fin 1 → Bool := fun _ => true
def WX : PauliWord (Fin 1) := fun _ => 1

lemma f1_cases (x : Fin 1 → Bool) : x = x0 ∨ x = x1 := by
  cases h : x 0
  · left
    funext i
    fin_cases i
    simpa [x0] using h
  · right
    funext i
    fin_cases i
    simpa [x1] using h

lemma x0_ne_x1 : x0 ≠ x1 := fun h => by
  have := congrFun h 0
  simp [x0, x1] at this

lemma sum_f1 {M : Type} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x, f x = f x0 + f x1 := by
  have : (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact f1_cases x
  rw [this, Finset.sum_pair x0_ne_x1]

lemma e0_x0 : (e0 : (Fin 1 → Bool) → ℂ) x0 = 1 := by
  show (if x0 = (fun _ => false) then (1 : ℂ) else 0) = 1
  exact if_pos rfl
lemma e0_x1 : (e0 : (Fin 1 → Bool) → ℂ) x1 = 0 := by
  simp only [e0]
  rw [if_neg]
  intro h
  have := congrFun h 0
  simp [x1] at this

lemma e1_x0 : (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) x0 = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_f1, e0_x0, e0_x1]
  simp [pauliOp, tensorOp, WX, x0, pauli1, QAlgorithms.pauliX]

lemma e1_x1 : (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) x1 = 1 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_f1, e0_x0, e0_x1]
  simp [pauliOp, tensorOp, WX, x0, x1, pauli1, QAlgorithms.pauliX]

lemma e0_orth : star (e0 : (Fin 1 → Bool) → ℂ) ⬝ᵥ (pauliOp WX *ᵥ e0) = 0 := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_f1, e0_x0, e0_x1, e1_x0, e1_x1]
  simp

lemma e0_self : star (e0 : (Fin 1 → Bool) → ℂ) ⬝ᵥ e0 = 1 := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_f1, e0_x0, e0_x1]
  simp

lemma nbr_x0 (k : ℕ) : nbr (e0 : (Fin 1 → Bool) → ℂ) WX k x0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [nbr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0_x0, e1_x0, mul_zero, add_zero,
    mul_one]

lemma nbr_x1 (k : ℕ) :
    nbr (e0 : (Fin 1 → Bool) → ℂ) WX k x1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k := by
  simp only [nbr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0_x1, e1_x1, mul_one, zero_add]

lemma ovl_f1 (ρ : Mat 1) (χ : (Fin 1 → Bool) → ℂ) :
    ovl ρ (proj χ) = (ρ x0 x0 * (χ x0 * star (χ x0)) + ρ x0 x1 * (χ x1 * star (χ x0)) +
      (ρ x1 x0 * (χ x0 * star (χ x1)) + ρ x1 x1 * (χ x1 * star (χ x1)))).re := by
  simp only [ovl, Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, vecMulVec_apply,
    Pi.star_apply]
  rw [sum_f1, sum_f1, sum_f1]

lemma cstar_c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [mul_comm]
  exact csq

lemma proj_nbr_00 (k : ℕ) : proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x0 x0 = 1 / 2 := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, cstar_c]

lemma proj_nbr_01 (k : ℕ) :
    proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x0 x1 = 1 / 2 * star (Complex.I ^ k) := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, nbr_x1, star_mul', ← mul_assoc, cstar_c]

lemma proj_nbr_10 (k : ℕ) :
    proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x1 x0 = 1 / 2 * Complex.I ^ k := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, nbr_x1, mul_comm _ (Complex.I ^ k), mul_assoc,
    cstar_c, mul_comm]

lemma proj_nbr_11 (k : ℕ) : proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x1 x1 = 1 / 2 := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x1, star_mul']
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        star (Complex.I ^ k)) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
        (star (Complex.I ^ k) * Complex.I ^ k) := by ring
    _ = 1 / 2 := by rw [cstar_c, I_pow_star_mul, mul_one]

lemma part2 (ρ : Mat 1) (hρ : IsDensity ρ) (hns : ρ ∉ STAB) : TriangleDetected ρ := by
  have hH : ρᴴ = ρ := hρ.1.1
  have htr : ρ x0 x0 + ρ x1 x1 = 1 := by
    have := hρ.2
    rw [Matrix.trace] at this
    simp only [Matrix.diag] at this
    rwa [sum_f1] at this
  have h10 : ρ x1 x0 = star (ρ x0 x1) := by
    have := congrFun (congrFun hH x1) x0
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have h00 : star (ρ x0 x0) = ρ x0 x0 := by
    have := congrFun (congrFun hH x0) x0
    rw [Matrix.conjTranspose_apply] at this
    exact this
  have h00im : (ρ x0 x0).im = 0 := Complex.conj_eq_iff_im.mp h00
  have h11 : ρ x1 x1 = 1 - ρ x0 x0 := by linear_combination htr
  set p := (ρ x0 x0).re with hp
  set u := (ρ x0 x1).re with hu
  set v := (ρ x0 x1).im with hv
  have hρ00 : ρ x0 x0 = (p : ℂ) := Complex.ext (by simp [hp]) (by simp [h00im])
  have hρ01 : ρ x0 x1 = ⟨u, v⟩ := Complex.ext rfl rfl
  have hF0 : ovl ρ (proj e0) = p := by
    rw [ovl_f1, e0_x0, e0_x1]
    simp [hp]
  have hF1 : ovl ρ (proj (pauliOp WX *ᵥ e0)) = 1 - p := by
    rw [ovl_f1, e1_x0, e1_x1]
    simp [h11, hp]
  have hFk : ∀ k, ovl ρ (proj (nbr e0 WX k)) = 1 / 2 + (ρ x0 x1 * Complex.I ^ k).re := by
    intro k
    rw [ovl_f1, nbr_x0, nbr_x1, h10, h11]
    set c := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    set w := ρ x0 x1 * Complex.I ^ k
    have hI := I_pow_star_mul k
    have hcs : c * star c = 1 / 2 := cstar_c
    have hE : ρ x0 x0 * (c * star c) + ρ x0 x1 * (c * Complex.I ^ k * star c) +
        (star (ρ x0 x1) * (c * star (c * Complex.I ^ k)) +
          (1 - ρ x0 x0) * (c * Complex.I ^ k * star (c * Complex.I ^ k))) =
        (((1 / 2 + w.re : ℝ)) : ℂ) := by
      have hw : w + star w = ((2 * w.re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.add_conj]
      simp only [star_mul']
      have : (((1 / 2 + w.re : ℝ)) : ℂ) = 1 / 2 * (1 + (w + star w)) := by
        rw [hw]
        push_cast
        ring
      rw [this]
      simp only [w, star_mul']
      linear_combination (ρ x0 x0 + ρ x0 x1 * Complex.I ^ k +
          star (ρ x0 x1) * star (Complex.I ^ k) +
          (1 - ρ x0 x0) * (Complex.I ^ k * star (Complex.I ^ k))) * hcs +
        1 / 2 * (1 - ρ x0 x0) * hI
    rw [hE, Complex.ofReal_re]
  have hR0 : (ρ x0 x1 * Complex.I ^ 0).re = u := by simp [hu]
  have hR1 : (ρ x0 x1 * Complex.I ^ 1).re = -v := by simp [hv]
  have hR2 : (ρ x0 x1 * Complex.I ^ 2).re = -u := by simp [hu]
  have hR3 : (ρ x0 x1 * Complex.I ^ 3).re = v := by
    rw [pow_succ, Complex.I_sq]
    simp [hv]
  have hS1 : IsStabilizerState (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) :=
    pauli_image_stab e0 e0_stab WX
  obtain ⟨hn0, S0, hs0, h10', hm0, hc0, hneg0, hcard0, hfix0⟩ :=
    (e0_stab : IsStabilizerState (e0 : (Fin 1 → Bool) → ℂ))
  have hG0 : SG S0 := ⟨hs0, h10', hm0, hc0, hneg0⟩
  have hN : ∀ k, IsStabilizerState (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) := fun k =>
    neighbor_stab e0 S0 hG0 hG0.finite hcard0 hfix0 hn0 WX e0_orth k
  have hbase : ∀ k, ovl (proj e0) (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2 :=
    nbr_ovl_base e0_self e0_orth
  have hflip : ∀ k, ovl (proj (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2 := nbr_ovl_flip e0_self e0_orth
  have hpair : ∀ k, ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX (k + 1))) = 1 / 2 := nbr_ovl_pair e0_self e0_orth
  have hp01 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1)) = 1 / 2 := hpair 0
  have hp23 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)) = 1 / 2 := hpair 2
  have hp21 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1)) = 1 / 2 := by
    rw [ovl_proj_comm]
    exact hpair 1
  have hp03 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)) = 1 / 2 := by
    rw [ovl_proj_comm]
    have := hpair 3
    rwa [show (3 : ℕ) + 1 = 0 + 4 by rfl, nbr_four] at this
  by_cases hcond : |p - 1 / 2| + |u| + |v| ≤ 1 / 2
  · exfalso
    apply hns
    have hpa : 0 ≤ p - (|u| + |v|) := by
      have := neg_abs_le (p - 1 / 2)
      linarith
    have hpb : 0 ≤ 1 - p - (|u| + |v|) := by
      have := le_abs_self (p - 1 / 2)
      linarith
    have hmax : ∀ t : ℝ, max t 0 - max (-t) 0 = t ∧ max t 0 + max (-t) 0 = |t| := by
      intro t
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
        constructor <;> ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
        constructor <;> ring
    obtain ⟨hu1, hu2⟩ := hmax u
    obtain ⟨hv1, hv2⟩ := hmax v
    have hua0 : 0 ≤ max u 0 := le_max_right _ _
    have hub0 : 0 ≤ max (-u) 0 := le_max_right _ _
    have hva0 : 0 ≤ max v 0 := le_max_right _ _
    have hvb0 : 0 ≤ max (-v) 0 := le_max_right _ _
    let w : Fin 6 → ℝ := ![p - (|u| + |v|), 1 - p - (|u| + |v|), 2 * max u 0, 2 * max (-v) 0,
      2 * max (-u) 0, 2 * max v 0]
    let z : Fin 6 → Mat 1 := ![proj e0, proj (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)),
      proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0), proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1),
      proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2), proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i, w i = 1 := by
      simp only [Fin.sum_univ_six, w, Matrix.cons_val]
      linarith
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 6)), z i ∈
        {ρ : Mat 1 | ∃ ψ : (Fin 1 → Bool) → ℂ, IsStabilizerState ψ ∧ ρ = vecMulVec ψ (star ψ)} := by
      intro i _
      fin_cases i
      · exact ⟨e0, e0_stab, rfl⟩
      · exact ⟨_, hS1, rfl⟩
      · exact ⟨_, hN 0, rfl⟩
      · exact ⟨_, hN 1, rfl⟩
      · exact ⟨_, hN 2, rfl⟩
      · exact ⟨_, hN 3, rfl⟩
    have hmem := (convex_convexHull ℝ _).sum_mem hw0 hw1
      (fun i hi => subset_convexHull ℝ _ (hz i hi))
    have hI1 : star (Complex.I ^ 1) = -Complex.I := by simp
    have hI2 : star (Complex.I ^ 2) = -1 := by simp
    have hI3 : star (Complex.I ^ 3) = Complex.I := by
      rw [pow_succ, Complex.I_sq]
      simp
    have hJ2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hJ3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have heq : ∑ i, w i • z i = ρ := by
      ext x y
      rw [Matrix.sum_apply, Fin.sum_univ_six]
      simp only [Matrix.smul_apply, w, z, Matrix.cons_val]
      rcases f1_cases x with rfl | rfl <;> rcases f1_cases y with rfl | rfl
      · rw [proj_nbr_00, proj_nbr_00, proj_nbr_00, proj_nbr_00, hρ00]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e1_x0]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_01, proj_nbr_01, proj_nbr_01, proj_nbr_01, hρ01, hI1, hI2, hI3]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e0_x1, e1_x0, e1_x1]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_10, proj_nbr_10, proj_nbr_10, proj_nbr_10, h10, hρ01, hJ2, hJ3]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e0_x1, e1_x0, e1_x1]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_11, proj_nbr_11, proj_nbr_11, proj_nbr_11, h11, hρ00]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x1, e1_x1]
        apply Complex.ext <;> simp <;> linarith
    rw [← heq]
    exact hmem
  · push Not at hcond
    obtain ⟨ψ₁, hψ₁s, hψ₁b, hFψ₁⟩ : ∃ ψ₁ : Ket 1, IsStabilizerState ψ₁ ∧
        (∀ k, ovl (proj ψ₁) (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2) ∧
        ovl ρ (proj ψ₁) = 1 / 2 + |p - 1 / 2| := by
      rcases le_or_gt (1 / 2) p with h | h
      · exact ⟨e0, e0_stab, hbase, by rw [hF0, abs_of_nonneg (by linarith)]; ring⟩
      · exact ⟨_, hS1, hflip, by rw [hF1, abs_of_neg (by linarith)]; ring⟩
    obtain ⟨k₂, hk₂, hF₂⟩ : ∃ k₂ : ℕ, (k₂ = 0 ∨ k₂ = 2) ∧
        ovl ρ (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₂)) = 1 / 2 - |u| := by
      rcases le_or_gt 0 u with h | h
      · exact ⟨2, Or.inr rfl, by rw [hFk, hR2, abs_of_nonneg h]; ring⟩
      · exact ⟨0, Or.inl rfl, by rw [hFk, hR0, abs_of_neg h]; ring⟩
    obtain ⟨k₃, hk₃, hF₃⟩ : ∃ k₃ : ℕ, (k₃ = 1 ∨ k₃ = 3) ∧
        ovl ρ (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₃)) = 1 / 2 - |v| := by
      rcases le_or_gt 0 v with h | h
      · exact ⟨1, Or.inl rfl, by rw [hFk, hR1, abs_of_nonneg h]; ring⟩
      · exact ⟨3, Or.inr rfl, by rw [hFk, hR3, abs_of_neg h]; ring⟩
    have h23 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₂))
        (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₃)) = 1 / 2 := by
      rcases hk₂ with rfl | rfl <;> rcases hk₃ with rfl | rfl
      · exact hp01
      · exact hp03
      · exact hp21
      · exact hp23
    refine ⟨ψ₁, nbr e0 WX k₂, nbr e0 WX k₃, ⟨hψ₁s, hN k₂, hN k₃, hψ₁b k₂, h23, hψ₁b k₃⟩, ?_⟩
    rw [hFψ₁, hF₂, hF₃]
    linarith

/-! ## Lower bound on the maximal stabilizer fidelity -/

lemma fmax_bound {n : ℕ} (φ : Ket n) (hφ : IsUnitKet φ) :
    ∃ ψ₁ : Ket n, IsStabilizerState ψ₁ ∧
      (2 : ℝ) ^ n ≤ Complex.normSq (star φ ⬝ᵥ ψ₁) *
        ((2 : ℝ) ^ n + 2 / 5 * ((4 : ℝ) ^ n - (2 : ℝ) ^ n)) := by
  classical
  have hφφ : star φ ⬝ᵥ φ = 1 := dot_self_one φ hφ
  obtain ⟨X₁, ⟨ψ₁, hψ₁, rfl⟩, hmax⟩ := Set.exists_max_image
    {X : Op (Fin n) | ∃ ψ, IsStabilizerState ψ ∧ X = proj ψ} (fun X => ovl (proj φ) X)
    stabProj_finite' ⟨proj e0, e0, e0_stab, rfl⟩
  have hmax' : ∀ χ, IsStabilizerState χ →
      Complex.normSq (star φ ⬝ᵥ χ) ≤ Complex.normSq (star φ ⬝ᵥ ψ₁) := by
    intro χ hχ
    have := hmax (proj χ) ⟨χ, hχ, rfl⟩
    simp only [ovl_proj] at this
    exact this
  refine ⟨ψ₁, hψ₁, ?_⟩
  have hψ₁' := hψ₁
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := hψ₁'
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hf1 := hG1.finite
  have hψψ : star ψ₁ ⬝ᵥ ψ₁ = 1 := dot_self_one ψ₁ hn1
  set A := Complex.normSq (star φ ⬝ᵥ ψ₁) with hAdef
  have hA0 : 0 ≤ A := Complex.normSq_nonneg _
  -- termwise bound
  have hterm : ∀ W : PauliWord (Fin n), Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) ≤
      A * Complex.normSq (star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) +
        2 / 5 * A * (1 - Complex.normSq (star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁))) := by
    intro W
    rcases pauli_dichotomy ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W with horth | ⟨hμ, hμ1⟩
    · rw [horth, map_zero, mul_zero, zero_add, sub_zero, mul_one]
      set a := star φ ⬝ᵥ ψ₁ with ha
      set b := star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁) with hb
      set z := star a * b with hz
      have hstab : ∀ k, IsStabilizerState (nbr ψ₁ W k) := fun k =>
        neighbor_stab ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W horth k
      have hle : ∀ k, (Complex.normSq a + Complex.normSq b) / 2 + (Complex.I ^ k * z).re ≤
          Complex.normSq a := fun k => (nbr_F φ k) ▸ hmax' _ (hstab k)
      have hz0 : (Complex.I ^ 0 * z).re = z.re := by simp
      have hz1 : (Complex.I ^ 1 * z).re = -z.im := by simp
      have hz2 : (Complex.I ^ 2 * z).re = -z.re := by simp
      have hz3 : (Complex.I ^ 3 * z).re = z.im := by
        rw [pow_succ, Complex.I_sq]
        simp
      have hzn : z.re * z.re + z.im * z.im = Complex.normSq a * Complex.normSq b := by
        rw [← Complex.normSq_apply, hz, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      have h3 := hle 3
      rw [hz0] at h0
      rw [hz1] at h1
      rw [hz2] at h2
      rw [hz3] at h3
      set x := z.re
      set y := z.im
      set B := Complex.normSq b
      have hB0 : 0 ≤ B := Complex.normSq_nonneg _
      have hs : A ≥ B + (|x| + |y|) := by
        rcases abs_cases x with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
          rcases abs_cases y with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;> rw [hx1, hy1] <;> linarith
      have hsq : (|x| + |y|) * (|x| + |y|) ≥ x * x + y * y := by
        have e1 : |x| * |x| = x * x := by rw [← abs_mul, abs_mul_self]
        have e2 : |y| * |y| = y * y := by rw [← abs_mul, abs_mul_self]
        nlinarith [abs_nonneg x, abs_nonneg y]
      have hs0 : 0 ≤ |x| + |y| := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    · rw [hμ1, mul_one, sub_self, mul_zero, add_zero, hμ, dotProduct_smul, smul_eq_mul,
        Complex.normSq_mul, hμ1, one_mul]
  have h1 := twirl_sum φ ψ₁ hφφ hψψ
  have h2 := twirl_sum ψ₁ ψ₁ hψψ hψψ
  have hsum := Finset.sum_le_sum (fun W (_ : W ∈ Finset.univ) => hterm W)
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    h2, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hsum
  simp only [nsmul_eq_mul, mul_one] at hsum
  push_cast at hsum
  nlinarith

/-! ## An explicit three-qubit state -/

def y000 : Fin 3 → Bool := fun _ => false
def y100 : Fin 3 → Bool := fun i => decide (i = 0)
def W0 : PauliWord (Fin 3) := fun i => if i = 0 then 1 else 0

/-- Computational basis vector. -/
def bv (x : Fin 3 → Bool) : (Fin 3 → Bool) → ℂ := fun y => if y = x then 1 else 0

lemma y000_ne_y100 : y000 ≠ y100 := by
  intro h
  have := congrFun h 0
  simp [y000, y100] at this

lemma e0_eq_bv : (e0 : (Fin 3 → Bool) → ℂ) = bv y000 := by
  funext x
  unfold e0 bv
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h1.trans rfl) h2
  · exact absurd (h2.trans rfl) h1
  · rfl

lemma dot_bv (ψ : (Fin 3 → Bool) → ℂ) (x : Fin 3 → Bool) : star ψ ⬝ᵥ bv x = star (ψ x) := by
  simp only [dotProduct, bv, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma bv_dot (ψ : (Fin 3 → Bool) → ℂ) (x : Fin 3 → Bool) : star (bv x) ⬝ᵥ ψ = ψ x := by
  rw [dot_conj, dot_bv, star_star]

lemma y100_iff (x : Fin 3 → Bool) : x = y100 ↔ (x 0 = true ∧ x 1 = false ∧ x 2 = false) := by
  constructor
  · rintro rfl
    simp [y100]
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [y100, h0, h1, h2]

lemma Pe0_eq : pauliOp W0 *ᵥ (e0 : (Fin 3 → Bool) → ℂ) = bv y100 := by
  funext x
  rw [e0_eq_bv]
  simp only [Matrix.mulVec, dotProduct, bv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [pauliOp, tensorOp, Matrix.of_apply, Fin.prod_univ_three, W0, y000]
  by_cases hx : x = y100
  · rw [if_pos hx]
    rw [y100_iff] at hx
    obtain ⟨h0, h1, h2⟩ := hx
    simp [h0, h1, h2, pauli1, QAlgorithms.pauliX, Matrix.one_apply]
  · rw [if_neg hx]
    rw [y100_iff] at hx
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp_all [pauli1, QAlgorithms.pauliX, Matrix.one_apply]

lemma e0_orth3 : star (e0 : (Fin 3 → Bool) → ℂ) ⬝ᵥ (pauliOp W0 *ᵥ e0) = 0 := by
  rw [Pe0_eq, dot_bv, e0_eq_bv]
  simp [bv, Ne.symm y000_ne_y100]

lemma e0_self3 : star (e0 : (Fin 3 → Bool) → ℂ) ⬝ᵥ e0 = 1 := by
  rw [e0_eq_bv, dot_bv]
  simp [bv]

noncomputable def c6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)⁻¹

lemma normSq_c6 : Complex.normSq c6 = 1 / 6 := by
  rw [c6, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The magic vector `u = (2|000⟩ − (1+i)|100⟩)/√6`. -/
noncomputable def uvec : (Fin 3 → Bool) → ℂ :=
  c6 • ((2 : ℂ) • bv y000 + (-1 - Complex.I) • bv y100)

noncomputable def cdiag (x : Fin 3 → Bool) : ℝ :=
  1 / 8 - (if x = y000 then 1 / 8 else 0) - (if x = y100 then 1 / 8 else 0)

lemma cdiag_nonneg (x : Fin 3 → Bool) : 0 ≤ cdiag x := by
  unfold cdiag
  by_cases h1 : x = y000
  · subst h1
    rw [if_pos rfl, if_neg y000_ne_y100]
    norm_num
  · by_cases h2 : x = y100
    · rw [if_neg h1, if_pos h2]
      norm_num
    · rw [if_neg h1, if_neg h2]
      norm_num

/-- The state `ρ = ¼|u⟩⟨u| + ⅛ Σ_{x ∉ {000,100}} |x⟩⟨x|`. -/
noncomputable def rho7 : Mat 3 :=
  ((1 / 4 : ℝ) : ℂ) • proj uvec + Matrix.diagonal (fun x => ((cdiag x : ℝ) : ℂ))

lemma ovl_proj_diag (ψ : (Fin 3 → Bool) → ℂ) (d : (Fin 3 → Bool) → ℝ) :
    ovl (proj ψ) (Matrix.diagonal (fun x => ((d x : ℝ) : ℂ))) =
      ∑ x, d x * Complex.normSq (ψ x) := by
  simp only [ovl, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, proj,
    vecMulVec_apply, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma ovl_rho7 (ψ : (Fin 3 → Bool) → ℂ) :
    ovl (proj ψ) rho7 = 1 / 4 * Complex.normSq (star ψ ⬝ᵥ uvec) +
      ∑ x, cdiag x * Complex.normSq (ψ x) := by
  rw [rho7]
  simp only [ovl, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h1 := ovl_proj ψ uvec
  have h2 := ovl_proj_diag ψ cdiag
  simp only [ovl] at h1 h2
  rw [h1, h2]

lemma dot_uvec (ψ : (Fin 3 → Bool) → ℂ) :
    star ψ ⬝ᵥ uvec = c6 * (2 * star (ψ y000) + (-1 - Complex.I) * star (ψ y100)) := by
  rw [uvec, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_bv, dot_bv]
  simp only [smul_eq_mul]

lemma cs2 (a b c d : ℂ) :
    Complex.normSq (a * b + c * d) ≤ (Complex.normSq a + Complex.normSq c) *
      (Complex.normSq b + Complex.normSq d) := by
  have key : (Complex.normSq a + Complex.normSq c) * (Complex.normSq b + Complex.normSq d) -
      Complex.normSq (a * b + c * d) =
      Complex.normSq (a * (starRingEnd ℂ) d - (starRingEnd ℂ) b * c) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have := Complex.normSq_nonneg (a * (starRingEnd ℂ) d - (starRingEnd ℂ) b * c)
  linarith

lemma sum_cdiag (ψ : (Fin 3 → Bool) → ℂ) :
    ∑ x, cdiag x * Complex.normSq (ψ x) = 1 / 8 * ∑ x, Complex.normSq (ψ x) -
      1 / 8 * Complex.normSq (ψ y000) - 1 / 8 * Complex.normSq (ψ y100) := by
  simp only [cdiag, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.mul_sum]

lemma rho7_bound (ψ : (Fin 3 → Bool) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ovl (proj ψ) rho7 ≤ 1 / 4 := by
  have hs : ∑ x, Complex.normSq (ψ x) = 1 := by
    simp only [← Complex.sq_norm]
    exact hψ
  rw [ovl_rho7, sum_cdiag, hs, dot_uvec, Complex.normSq_mul, normSq_c6]
  have hcs := cs2 2 (star (ψ y000)) (-1 - Complex.I) (star (ψ y100))
  have hn2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have hn3 : Complex.normSq (-1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  have e1 : Complex.normSq (star (ψ y000)) = Complex.normSq (ψ y000) := Complex.normSq_conj _
  have e2 : Complex.normSq (star (ψ y100)) = Complex.normSq (ψ y100) := Complex.normSq_conj _
  rw [hn2, hn3, e1, e2] at hcs
  have hβ : Complex.normSq (ψ y000) + Complex.normSq (ψ y100) ≤ 1 := by
    rw [← hs]
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => Complex.normSq (ψ x))
      (Finset.subset_univ {y000, y100}) (fun x _ _ => Complex.normSq_nonneg _)
    rwa [Finset.sum_pair y000_ne_y100] at this
  nlinarith [Complex.normSq_nonneg (ψ y000), Complex.normSq_nonneg (ψ y100)]

lemma rho7_density : IsDensity rho7 := by
  refine ⟨?_, ?_⟩
  · apply Matrix.PosSemidef.add
    · exact (Matrix.posSemidef_vecMulVec_self_star uvec).smul
        (Complex.zero_le_real.mpr (by norm_num))
    · apply Matrix.PosSemidef.diagonal
      intro x
      exact Complex.zero_le_real.mpr (cdiag_nonneg x)
  · rw [rho7, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_diagonal]
    have htu : (proj uvec).trace = 1 := by
      have : star uvec ⬝ᵥ uvec = 1 := by
        have hu0 : uvec y000 = c6 * 2 := by
          simp [uvec, bv, y000_ne_y100]
        have hu1 : uvec y100 = c6 * (-1 - Complex.I) := by
          simp [uvec, bv, Ne.symm y000_ne_y100]
        have hc' : c6 * star c6 = 1 / 6 := by
          have : ((Complex.normSq c6 : ℝ) : ℂ) = ((1 / 6 : ℝ) : ℂ) := by rw [normSq_c6]
          rw [Complex.normSq_eq_conj_mul_self] at this
          rw [mul_comm, Complex.star_def, this]
          push_cast
          ring
        have hI : (-1 - Complex.I) * star (-1 - Complex.I) = 2 := by
          rw [Complex.star_def]
          apply Complex.ext <;> simp <;> norm_num
        have h2 : star (2 : ℂ) = 2 := by simp
        rw [dot_uvec, hu0, hu1, star_mul', star_mul', h2]
        linear_combination (4 + (-1 - Complex.I) * star (-1 - Complex.I)) * hc' + 1 / 6 * hI
      rw [Matrix.trace, ← this]
      simp only [Matrix.diag, proj, vecMulVec_apply, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [htu]
    have hsum : ∑ x, ((cdiag x : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [cdiag, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      norm_num
    rw [hsum]
    push_cast
    norm_num

lemma ovl_comm_mat {n : ℕ} (A B : Mat n) : ovl A B = ovl B A := by
  unfold ovl
  rw [Matrix.trace_mul_comm]

lemma cdiag_y000 : cdiag y000 = 0 := by
  simp [cdiag, y000_ne_y100]

lemma cdiag_y100 : cdiag y100 = 0 := by
  simp [cdiag, Ne.symm y000_ne_y100]

lemma uvec_y000 : uvec y000 = c6 * 2 := by
  simp [uvec, bv, y000_ne_y100]

lemma uvec_y100 : uvec y100 = c6 * (-1 - Complex.I) := by
  simp [uvec, bv, Ne.symm y000_ne_y100]

lemma nbr3_eq (k : ℕ) : nbr (e0 : (Fin 3 → Bool) → ℂ) W0 k =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (bv y000 + Complex.I ^ k • bv y100) := by
  rw [nbr, Pe0_eq, e0_eq_bv]

lemma F_rho7_e0 : ovl rho7 (proj e0) = 1 / 6 := by
  rw [ovl_comm_mat, ovl_rho7, e0_eq_bv, bv_dot, uvec_y000, Complex.normSq_mul, normSq_c6]
  have hz : ∑ x, cdiag x * Complex.normSq (bv y000 x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : x = y000
    · rw [h, cdiag_y000, zero_mul]
    · simp [bv, h]
  rw [hz]
  norm_num [Complex.normSq_apply]

lemma F_rho7_nbr (k : ℕ) (hk : Complex.normSq (2 + Complex.I ^ k * (-1 + Complex.I)) = 2) :
    ovl rho7 (proj (nbr (e0 : (Fin 3 → Bool) → ℂ) W0 k)) = 1 / 24 := by
  rw [ovl_comm_mat, ovl_rho7, dot_conj, Complex.star_def, Complex.normSq_conj, nbr3_eq]
  have hz : ∑ x, cdiag x * Complex.normSq ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (bv y000 + Complex.I ^ k • bv y100)) x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : x = y000
    · rw [h1, cdiag_y000, zero_mul]
    · by_cases h2 : x = y100
      · rw [h2, cdiag_y100, zero_mul]
      · simp [bv, h1, h2]
  rw [hz, add_zero, dotProduct_smul, dotProduct_add, dotProduct_smul, dot_bv, dot_bv,
    uvec_y000, uvec_y100, smul_eq_mul, smul_eq_mul, Complex.normSq_mul, normSq_c]
  have e : star (c6 * 2) + Complex.I ^ k * star (c6 * (-1 - Complex.I)) =
      star c6 * (2 + Complex.I ^ k * (-1 + Complex.I)) := by
    rw [star_mul', star_mul']
    have h2 : star (2 : ℂ) = 2 := by simp
    have h3 : star (-1 - Complex.I) = -1 + Complex.I := by
      rw [Complex.star_def]
      apply Complex.ext <;> simp
    rw [h2, h3]
    ring
  rw [e, Complex.normSq_mul, hk]
  have : Complex.normSq (star c6) = 1 / 6 := by
    rw [Complex.star_def, Complex.normSq_conj, normSq_c6]
  rw [this]
  norm_num

lemma rho7_detected : TriangleDetected rho7 := by
  obtain ⟨hn0, S0, hs0, h10', hm0, hc0, hneg0, hcard0, hfix0⟩ :=
    (e0_stab : IsStabilizerState (e0 : (Fin 3 → Bool) → ℂ))
  have hG0 : SG S0 := ⟨hs0, h10', hm0, hc0, hneg0⟩
  have hN : ∀ k, IsStabilizerState (nbr (e0 : (Fin 3 → Bool) → ℂ) W0 k) := fun k =>
    neighbor_stab e0 S0 hG0 hG0.finite hcard0 hfix0 hn0 W0 e0_orth3 k
  refine ⟨e0, nbr e0 W0 0, nbr e0 W0 1, ⟨e0_stab, hN 0, hN 1,
    nbr_ovl_base e0_self3 e0_orth3 0, nbr_ovl_pair e0_self3 e0_orth3 0,
    nbr_ovl_base e0_self3 e0_orth3 1⟩, ?_⟩
  have hk0 : Complex.normSq (2 + Complex.I ^ 0 * (-1 + Complex.I)) = 2 := by
    norm_num [Complex.normSq_apply]
  have hk1 : Complex.normSq (2 + Complex.I ^ 1 * (-1 + Complex.I)) = 2 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [F_rho7_e0, F_rho7_nbr 0 hk0, F_rho7_nbr 1 hk1]
  norm_num

end W77T7

theorem solution :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧
      ∀ (α : ℝ) (ψ : Ket n), IsUnitKet ψ →
        IsMagicWitness ((α : ℂ) • (1 : Mat n) - proj ψ) →
        0 ≤ ovl ((α : ℂ) • (1 : Mat n) - proj ψ) ρ := by
  refine ⟨3, by norm_num, W77T7.rho7, W77T7.rho7_density,
    W77T7.part1 _ W77T7.rho7_detected, ?_⟩
  intro α ψ hψ hW
  obtain ⟨ψ₁, hψ₁, hb⟩ := W77T7.fmax_bound ψ hψ
  have hlin : ∀ X : Mat 3, ovl ((α : ℂ) • (1 : Mat 3) - proj ψ) X =
      α * X.trace.re - ovl (proj ψ) X := by
    intro X
    simp only [ovl, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  have hstab : proj ψ₁ ∈ (STAB : Set (Mat 3)) := subset_convexHull ℝ _ ⟨ψ₁, hψ₁, rfl⟩
  have h1 := hW.2 _ hstab
  rw [hlin] at h1
  have htr1 : (proj ψ₁).trace.re = 1 := by
    have := W77T7.dot_self_one ψ₁ hψ₁.1
    have e : (proj ψ₁).trace = star ψ₁ ⬝ᵥ ψ₁ := by
      simp only [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [e, this, Complex.one_re]
  rw [htr1, mul_one, W77T7.ovl_proj] at h1
  rw [hlin, W77T7.rho7_density.2, Complex.one_re, mul_one]
  have hb3 : 1 / 4 ≤ Complex.normSq (star ψ ⬝ᵥ ψ₁) := by
    norm_num at hb
    linarith
  have := W77T7.rho7_bound ψ hψ
  linarith

