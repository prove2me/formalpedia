-- Prove2me | solution 1 for EntAssistOneWay.Separation.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:32:35.682891+00:00
-- url     : https://prove2.me/submissions/89212235-3978-4f53-a56a-a5cc0abfa1a6

import Definitions.hex_49.hex_09.Def_EntAssistOneWay_Separation_OptimalSuccess

open scoped BigOperators ComplexOrder
open Classical
open BooleanHiddenPartition.LowerBounds
set_option autoImplicit false

open EntAssistOneWay.Separation

namespace P2M_7592d388

section Analytic

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma trace_mul_psd_nonneg {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h : (A * (star C * C)).trace = (C * A * star C).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

lemma re_trace_mul_le {n : Type} [Fintype n] [DecidableEq n] {A ρ : Matrix n n ℂ}
    (hA : A.IsHermitian) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (A * ρ).trace.re ≤ SYKEdge.opNorm A := by
  have h1 : A ≤ algebraMap ℝ (Matrix n n ℂ) ‖A‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self hA.isSelfAdjoint
  have h2 : (algebraMap ℝ (Matrix n n ℂ) ‖A‖ - A).PosSemidef := h1
  have h3 := trace_mul_psd_nonneg h2 hρ
  have h4 : ((algebraMap ℝ (Matrix n n ℂ) ‖A‖ - A) * ρ).trace = (‖A‖ : ℂ) - (A * ρ).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, htr]
    simp
  rw [h4] at h3
  have h5 := (Complex.nonneg_iff.mp h3).1
  simp only [Complex.sub_re, Complex.ofReal_re] at h5
  have h6 : SYKEdge.opNorm A = ‖A‖ := rfl
  linarith

lemma exists_density_attain {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (A * ρ).trace.re = SYKEdge.opNorm A := by
  have hmem : ‖A‖ ∈ spectrum ℝ A := CStarAlgebra.norm_mem_spectrum_of_nonneg hA.nonneg
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨k, hk⟩ := hmem
  set w := hA.isHermitian.eigenvectorBasis k with hw
  set v : n → ℂ := w.ofLp with hv
  have hnorm : ‖w‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 k
  have hinner : inner ℂ w w = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  refine ⟨Matrix.vecMulVec v (star v), Matrix.posSemidef_vecMulVec_self_star v, ?_, ?_⟩
  · rw [Matrix.trace_vecMulVec]
    exact hinner
  · have htr : (A * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ A.mulVec v := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [htr]
    have := hA.isHermitian.eigenvalues_eq k
    rw [hk] at this
    rw [← hw] at this
    have h6 : SYKEdge.opNorm A = ‖A‖ := rfl
    rw [h6, this]
    rfl

end Analytic

/-- The unbundled version of `povmValue`, as a function of the effect matrices. -/
noncomputable def rawValue {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom)
    (E : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ) : ℝ :=
  ∑ x : X, spectralNorm (∑ t : Dom,
    if t.val.1 = x then (μ.mass t : ℂ) • (if f t then E t.val.2 else 1 - E t.val.2) else 0)

lemma povmValue_eq_rawValue {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom)
    (M : Y → BinaryEffect (Fin (2 ^ C))) :
    povmValue Dom f μ M = rawValue Dom f μ (fun y => (M y).op) := rfl

section Compact

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma continuous_rawValue {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom) :
    Continuous (rawValue Dom f μ (C := C)) := by
  show Continuous (fun E : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ => ∑ x : X, ‖(∑ t : Dom,
    if t.val.1 = x then (μ.mass t : ℂ) • (if f t then E t.val.2 else 1 - E t.val.2) else 0)‖)
  refine continuous_finsetSum _ fun x _ => continuous_norm.comp ?_
  refine continuous_finsetSum _ fun t _ => ?_
  by_cases hx : t.val.1 = x
  · simp only [hx, if_true]
    cases hf : f t
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  · simp only [hx, if_false]
    exact continuous_const

lemma exists_max_raw {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom) :
    ∃ E : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ,
      (∀ y, (E y).PosSemidef ∧ (1 - E y).PosSemidef) ∧
      ∀ E' : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ,
        (∀ y, (E' y).PosSemidef ∧ (1 - E' y).PosSemidef) →
          rawValue Dom f μ E' ≤ rawValue Dom f μ E := by
  set S : Set (Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ) := {E | ∀ y, 0 ≤ E y ∧ E y ≤ 1} with hS
  have hSc : IsClosed S := by
    have : S = ⋂ y, (fun E : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ => E y) ⁻¹' Set.Icc 0 1 := by
      ext E; simp [hS]
    rw [this]
    exact isClosed_iInter fun y => isClosed_Icc.preimage (continuous_apply y)
  have hSsub : S ⊆ Metric.closedBall 0 1 := by
    intro E hE
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro y
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (E y) (hE y).1).mpr (hE y).2
  have hK : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hSc hSsub
  have hne : S.Nonempty := ⟨0, fun y => ⟨le_refl _, zero_le_one⟩⟩
  obtain ⟨E, hE, hmax⟩ := hK.exists_isMaxOn hne (continuous_rawValue Dom f μ).continuousOn
  have hE2 : ∀ y, 0 ≤ E y ∧ E y ≤ 1 := hE
  refine ⟨E, fun y => ⟨Matrix.nonneg_iff_posSemidef.mp (hE2 y).1, (hE2 y).2⟩, fun E' hE' => ?_⟩
  exact hmax (show E' ∈ S from fun y => ⟨Matrix.nonneg_iff_posSemidef.mpr (hE' y).1, (hE' y).2⟩)

end Compact

lemma posSemidef_A {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom)
    (E : Y → Matrix (Fin (2 ^ C)) (Fin (2 ^ C)) ℂ)
    (hE : ∀ y, (E y).PosSemidef ∧ (1 - E y).PosSemidef) (x : X) :
    (∑ t : Dom, if t.val.1 = x then (μ.mass t : ℂ) •
      (if f t then E t.val.2 else 1 - E t.val.2) else 0).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro t _
  have hμ : (0 : ℂ) ≤ (μ.mass t : ℂ) := by exact_mod_cast μ.nonneg t
  split_ifs with h1 h2
  · exact (hE _).1.smul hμ
  · exact (hE _).2.smul hμ
  · exact Matrix.PosSemidef.zero

lemma partialSuccess_eq {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom) (P : QuantumStrategy X Y C) :
    partialSuccess Dom f μ P = ∑ x : X, ((∑ t : Dom,
      if t.val.1 = x then (μ.mass t : ℂ) •
        (if f t then P.effect t.val.2 else 1 - P.effect t.val.2) else 0) * P.state x).trace.re := by
  have key : ∀ t : Dom, μ.mass t * (if f t then quantumAccept P t.val.1 t.val.2
      else 1 - quantumAccept P t.val.1 t.val.2) =
      (((μ.mass t : ℂ) • (if f t then P.effect t.val.2 else 1 - P.effect t.val.2)) *
        P.state t.val.1).trace.re := by
    intro t
    unfold quantumAccept
    cases hf : f t
    · simp only [Bool.false_eq_true, if_false]
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
        (P.density t.val.1).2]
      simp [Complex.mul_re]
    · simp only [if_true]
      rw [Matrix.smul_mul, Matrix.trace_smul]
      simp [Complex.mul_re]
  unfold partialSuccess
  rw [Finset.sum_congr rfl (fun t _ => key t)]
  simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : ∀ x : X, ((if t.val.1 = x then (μ.mass t : ℂ) •
      (if f t then P.effect t.val.2 else 1 - P.effect t.val.2) else 0) * P.state x).trace.re
      = if t.val.1 = x then (((μ.mass t : ℂ) •
          (if f t then P.effect t.val.2 else 1 - P.effect t.val.2)) * P.state x).trace.re
        else 0 := by
    intro x; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  rw [Finset.sum_ite_eq]
  simp

lemma part1 {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom) (P : QuantumStrategy X Y C) :
    partialSuccess Dom f μ P ≤ povmValue Dom f μ (strategyEffect P) := by
  rw [partialSuccess_eq, povmValue_eq_rawValue]
  unfold rawValue
  apply Finset.sum_le_sum
  intro x _
  exact re_trace_mul_le (posSemidef_A Dom f μ P.effect
    (fun y => ⟨P.positive y, P.complement_positive y⟩) x).isHermitian
    (P.density x).1 (P.density x).2

lemma part2 {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom)
    (M : Y → BinaryEffect (Fin (2 ^ C))) :
    ∃ P : QuantumStrategy X Y C,
      (∀ y, P.effect y = (M y).op) ∧ partialSuccess Dom f μ P = povmValue Dom f μ M := by
  have : Nonempty (Fin (2 ^ C)) := ⟨⟨0, by positivity⟩⟩
  have hA := posSemidef_A Dom f μ (fun y => (M y).op)
    (fun y => ⟨(M y).positive, (M y).complement_positive⟩)
  choose ρ hρ1 hρ2 hρ3 using fun x => exists_density_attain (hA x)
  refine ⟨⟨ρ, fun x => ⟨hρ1 x, hρ2 x⟩, fun y => (M y).op, fun y => (M y).positive,
    fun y => (M y).complement_positive⟩, fun y => rfl, ?_⟩
  rw [partialSuccess_eq, povmValue_eq_rawValue]
  unfold rawValue
  refine Finset.sum_congr rfl fun x _ => ?_
  exact hρ3 x

end P2M_7592d388

theorem solution (X Y : Type) [Fintype X] [Fintype Y]
    (Dom : Finset (X × Y)) (f : Dom → Bool) (μ : FiniteLaw Dom) (C : ℕ) :
    (∀ P : QuantumStrategy X Y C,
      partialSuccess Dom f μ P ≤ povmValue Dom f μ (strategyEffect P)) ∧
    (∀ M : Y → BinaryEffect (Fin (2 ^ C)),
      ∃ P : QuantumStrategy X Y C,
        (∀ y, P.effect y = (M y).op) ∧ partialSuccess Dom f μ P = povmValue Dom f μ M) ∧
    (∃ P : QuantumStrategy X Y C, ∀ Q : QuantumStrategy X Y C,
      partialSuccess Dom f μ Q ≤ partialSuccess Dom f μ P) := by
  refine ⟨fun P => P2M_7592d388.part1 Dom f μ P, fun M => P2M_7592d388.part2 Dom f μ M, ?_⟩
  obtain ⟨E, hE, hmax⟩ := P2M_7592d388.exists_max_raw (C := C) Dom f μ
  let M : Y → BinaryEffect (Fin (2 ^ C)) := fun y => ⟨E y, (hE y).1, (hE y).2⟩
  obtain ⟨P, -, hP⟩ := P2M_7592d388.part2 Dom f μ M
  refine ⟨P, fun Q => ?_⟩
  calc partialSuccess Dom f μ Q ≤ povmValue Dom f μ (strategyEffect Q) :=
        P2M_7592d388.part1 Dom f μ Q
    _ = P2M_7592d388.rawValue Dom f μ Q.effect := rfl
    _ ≤ P2M_7592d388.rawValue Dom f μ E :=
        hmax _ (fun y => ⟨Q.positive y, Q.complement_positive y⟩)
    _ = povmValue Dom f μ M := rfl
    _ = partialSuccess Dom f μ P := hP.symm
