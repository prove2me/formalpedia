-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P01.supportFailure_arbitraryRates
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:24:32.237819+00:00
-- url     : https://prove2.me/submissions/f0a30443-92ac-416b-af74-70bd9c09799f

import Definitions.hex_82.hex_64.Def_QAlgorithms_Papers_Independent_Advance50_P01

noncomputable section

open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P01
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded)
open QAlgorithms.Papers.Independent.Information100.P63 (normalCDF normalQuantile tensorPower)

attribute [local instance] Classical.propDecidable

namespace SFHelpers

variable {I : Type} [Fintype I] [DecidableEq I]

lemma tp_mul (n : ℕ) (X Y : Matrix I I ℂ) :
    tensorPower n (X * Y) = tensorPower n X * tensorPower n Y := by
  ext a b
  simp only [QAlgorithms.Papers.Independent.Information100.P63.tensorPower, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp [Finset.prod_mul_distrib]

lemma tp_conj (n : ℕ) (X : Matrix I I ℂ) :
    tensorPower n Xᴴ = (tensorPower n X)ᴴ := by
  ext a b
  simp [QAlgorithms.Papers.Independent.Information100.P63.tensorPower, Matrix.conjTranspose_apply]

lemma tp_trace (n : ℕ) (X : Matrix I I ℂ) :
    (tensorPower n X).trace = X.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag,
    QAlgorithms.Papers.Independent.Information100.P63.tensorPower]
  rw [← Fin.prod_const, Fintype.prod_sum]

lemma tp_psd (n : ℕ) (X : Matrix I I ℂ) (hX : X.PosSemidef) :
    (tensorPower n X).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [Matrix.star_eq_conjTranspose, tp_mul, tp_conj]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end SFHelpers

open SFHelpers in
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (rho sigma : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hsupport : ¬ SupportIncluded rho sigma) :
    QuantumLoss.umegakiEntropy rho sigma hrho hsigma = ⊤ ∧
      ∀ R : ℝ, Tendsto (constrainedTypeI rho sigma R 0 (fun _ => 0)) atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · simp only [QuantumLoss.umegakiEntropy]
    exact if_neg hsupport
  intro R
  have hsa : IsSelfAdjoint sigma := hsigma.1.isHermitian
  have hfin := Matrix.finite_real_spectrum (A := sigma)
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ sigma) := fun f => hfin.continuousOn _
  set P : Matrix I I ℂ := cfc (fun x : ℝ => x * x⁻¹) sigma with hPdef
  have hP1 : P = sigma * cfc (fun x : ℝ => x⁻¹) sigma := by
    rw [hPdef, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) sigma (hc _) (hc _), cfc_id' ℝ sigma]
  have hP2 : P = cfc (fun x : ℝ => x⁻¹) sigma * sigma := by
    rw [hPdef, show (fun x : ℝ => x * x⁻¹) = (fun x : ℝ => x⁻¹ * x) from
      funext fun x => mul_comm _ _,
      cfc_mul (fun x : ℝ => x⁻¹) (fun x : ℝ => x) sigma (hc _) (hc _), cfc_id' ℝ sigma]
  have hPh : Pᴴ = P := (cfc_predicate (fun x : ℝ => x * x⁻¹) sigma : IsSelfAdjoint P)
  have hPP : P * P = P := by
    rw [hPdef, ← cfc_mul _ _ sigma (hc _) (hc _)]
    congr 1; funext x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  have hsP : sigma * P = sigma := by
    have h1 : sigma * P = cfc (fun x : ℝ => x * (x * x⁻¹)) sigma := by
      rw [hPdef, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x * x⁻¹) sigma (hc _) (hc _),
        cfc_id' ℝ sigma]
    rw [h1]
    conv_rhs => rw [← cfc_id' ℝ sigma]
    congr 1; funext x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  -- the test
  have hTe : ∀ n : ℕ, IsEffect (1 - tensorPower n P) := by
    intro n
    have hTh : (tensorPower n P)ᴴ = tensorPower n P := by rw [← tp_conj, hPh]
    have hTT : tensorPower n P * tensorPower n P = tensorPower n P := by rw [← tp_mul, hPP]
    refine ⟨?_, ?_⟩
    · have : (1 - tensorPower n P) = (1 - tensorPower n P)ᴴ * (1 - tensorPower n P) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hTh]
        rw [sub_mul, mul_sub, mul_sub, hTT]; simp
      rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
    · have : (1 - (1 - tensorPower n P)) = (tensorPower n P)ᴴ * tensorPower n P := by
        rw [hTh, hTT]; simp
      rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  -- trace z
  set z : ℂ := (rho * P).trace with hz
  have hzPSD : 0 ≤ z := by
    have h1 : z = (Pᴴ * rho * P).trace := by
      rw [hz, hPh, Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_comm]
    rw [h1]; exact (hrho.1.conjTranspose_mul_mul_same P).trace_nonneg
  obtain ⟨v, hv1, hv2⟩ : ∃ v, sigma *ᵥ v = 0 ∧ rho *ᵥ v ≠ 0 := by
    unfold SupportIncluded at hsupport
    rw [SetLike.not_le_iff_exists] at hsupport
    obtain ⟨v, h1, h2⟩ := hsupport
    exact ⟨v, by simpa using h1, by simpa using h2⟩
  set Q : Matrix I I ℂ := 1 - P with hQ
  have hQh : Qᴴ = Q := by rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQQ : Q * Q = Q := by rw [hQ, sub_mul, mul_sub, mul_sub, hPP]; simp
  have hQv : Q *ᵥ v = v := by
    rw [hQ, Matrix.sub_mulVec, Matrix.one_mulVec, hP2, ← Matrix.mulVec_mulVec, hv1]; simp
  have hw : (rho * Q).trace ≠ 0 := by
    intro h0
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hrho.1.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    have h1 : (rho * Q).trace = ((B * Q)ᴴ * (B * Q)).trace := by
      rw [Matrix.conjTranspose_mul, hQh, hB]
      rw [Matrix.mul_assoc Q, Matrix.trace_mul_comm Q]
      simp only [Matrix.mul_assoc, hQQ]
    rw [h1, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h0
    apply hv2
    rw [← hQv, Matrix.mulVec_mulVec, hB, Matrix.mul_assoc, h0]; simp
  have hwPSD : 0 ≤ (rho * Q).trace := by
    have h1 : (rho * Q).trace = (Qᴴ * rho * Q).trace := by
      rw [hQh, Matrix.trace_mul_cycle, hQQ, Matrix.trace_mul_comm]
    rw [h1]; exact (hrho.1.conjTranspose_mul_mul_same Q).trace_nonneg
  have hzw : z = 1 - (rho * Q).trace := by
    rw [hz, hQ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, hrho.2]; ring
  set t : ℝ := z.re with ht
  have hzt : z = (t : ℂ) := by
    apply Complex.ext
    · simp [ht]
    · simp; exact ((Complex.le_def.1 hzPSD).2).symm
  have ht0 : 0 ≤ t := by simpa using (Complex.le_def.1 hzPSD).1
  have ht1 : t < 1 := by
    have hw0 : 0 < (rho * Q).trace := lt_of_le_of_ne hwPSD (Ne.symm hw)
    have := (Complex.lt_def.1 hw0).1
    have h2 : t = 1 - ((rho * Q).trace).re := by rw [ht, hzw]; simp
    simp at this; linarith
  -- bounds
  have hlow : ∀ n (A : IIDTest I n), 0 ≤ iidTypeI rho A := by
    intro n A
    simp only [iidTypeI, QAlgorithms.Papers.Independent.Dependency50.P28.typeI,
      QAlgorithms.Papers.Independent.Dependency50.P28.tr]
    have hps := tp_psd n rho hrho.1
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hps.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    have hA := A.2.2
    have h1 : (QAlgorithms.Papers.Independent.Information100.P60.copies n rho * (1 - A.val)).trace
        = (C * (1 - A.val) * Cᴴ).trace := by
      change (tensorPower n rho * (1 - A.val)).trace = _
      rw [hC, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1]
    have := (hA.mul_mul_conjTranspose_same C).trace_nonneg
    simpa using (Complex.le_def.1 this).1
  have hmem : ∀ n : ℕ, t ^ n ∈ {a : ℝ | ∃ A : IIDTest I n, a = iidTypeI rho A ∧
      typeII sigma A ≤ Real.exp (-(R * n + 0 * Real.sqrt n + (fun _ : ℕ => (0:ℝ)) n))} := by
    intro n
    refine ⟨⟨1 - tensorPower n P, hTe n⟩, ?_, ?_⟩
    · simp only [iidTypeI, QAlgorithms.Papers.Independent.Dependency50.P28.typeI,
        QAlgorithms.Papers.Independent.Dependency50.P28.tr]
      change t ^ n = (tensorPower n rho * (1 - (1 - tensorPower n P))).trace.re
      rw [sub_sub_cancel, ← tp_mul, tp_trace, ← hz, hzt, ← Complex.ofReal_pow, Complex.ofReal_re]
    · have h0 : typeII sigma (⟨1 - tensorPower n P, hTe n⟩ : IIDTest I n) = 0 := by
        simp only [typeII, iidMatrix]
        rw [Matrix.mul_sub, Matrix.mul_one, ← tp_mul, hsP, sub_self]; simp
      rw [h0]; exact (Real.exp_pos _).le
  have hup : ∀ n, constrainedTypeI rho sigma R 0 (fun _ => 0) n ≤ t ^ n := by
    intro n
    apply csInf_le _ (hmem n)
    refine ⟨0, ?_⟩
    rintro a ⟨A, rfl, -⟩
    exact hlow n A
  have hlo : ∀ n, 0 ≤ constrainedTypeI rho sigma R 0 (fun _ => 0) n := by
    intro n
    apply le_csInf ⟨_, hmem n⟩
    rintro a ⟨A, rfl, -⟩
    exact hlow n A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1) hlo hup
