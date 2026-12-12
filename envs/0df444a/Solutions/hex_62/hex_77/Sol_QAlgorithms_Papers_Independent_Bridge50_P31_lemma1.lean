-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:00:46.218044+00:00
-- url     : https://prove2.me/submissions/35bdc84d-1680-4aec-a4ec-5d0a93b7a335

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint)
open QAlgorithms.Papers.Independent.Support50.P12 (Alg AlgebraExtension PositiveOnConcreteAlgebra)
open QAlgorithms.Papers.Independent.Bridge50.P31 (FaithfulOn)

section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
private lemma trace_conjTranspose_mul_entries (X Y : Matrix I I ℂ) :
    (Xᴴ * Y).trace = ∑ p : I × I, conj (X p.1 p.2) * Y p.1 p.2 := by
  rw [Fintype.sum_prod_type' (fun i j => conj (X i j) * Y i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply]
  exact Finset.sum_comm

omit [DecidableEq J] in
private lemma trace_channelAdjoint (T : MatrixMap I J) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    ((T X)ᴴ * Y).trace = (Xᴴ * channelAdjoint T Y).trace := by
  have hX : (∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ)) = X := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single X).symm
  have hTX (k l : J) : T X k l =
      ∑ p : I × I, X p.1 p.2 * T (Matrix.single p.1 p.2 1) k l := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Fintype.sum_prod_type' (fun i j => X i j * T (Matrix.single i j 1) k l)).symm
  have hAdjoint (i j : I) : channelAdjoint T Y i j =
      ∑ q : J × J, conj (T (Matrix.single i j 1) q.1 q.2) * Y q.1 q.2 := by
    exact (Fintype.sum_prod_type' (fun k l => conj (T (Matrix.single i j 1) k l) * Y k l)).symm
  simp_rw [trace_conjTranspose_mul_entries, hTX, hAdjoint, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma trace_mul_nonneg_of_posSemidef {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [Matrix.star_eq_conjTranspose, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * Y)]
  exact (hY.mul_mul_conjTranspose_same C).trace_nonneg

private lemma eq_zero_of_trace_mul_eq_zero {X Y : Matrix I I ℂ}
    (hX : X.PosDef) (hY : Y.PosSemidef) (h : (X * Y).trace = 0) : Y = 0 := by
  obtain ⟨C, hC, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hX.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * Y)] at h
  have hsandwich := (hY.mul_mul_conjTranspose_same C).trace_eq_zero_iff.mp h
  have hCStar : IsUnit Cᴴ := hC.star
  apply hC.mul_left_cancel
  apply hCStar.mul_right_cancel
  simpa only [zero_mul, mul_zero] using hsandwich

private lemma exists_posSemidef_annihilator (B : Alg J) {M : Matrix J J ℂ} (hM : M ∈ B)
    (hMpos : M.PosSemidef) (hMsingular : ¬ IsUnit M) :
    ∃ P ∈ B, P.PosSemidef ∧ P ≠ 0 ∧ M * P = 0 := by
  let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  let P := cfc f M
  let : IsClosed (B : Set (Matrix J J ℂ)) := B.toSubmodule.closed_of_finiteDimensional
  have hf : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have hz : 0 ∈ spectrum ℝ M := by
    by_contra h
    exact hMsingular (spectrum.isUnit_of_zero_notMem ℝ h)
  refine ⟨P, cfc_mem (𝕜' := ℂ) f hM, ?_, ?_, ?_⟩
  · apply Matrix.nonneg_iff_posSemidef.mp
    exact cfc_nonneg fun t _ => by simp [f]; split <;> norm_num
  · intro h
    have heq : cfc f M = cfc (fun _ : ℝ => 0) M := by simpa [P] using h
    have hval := eqOn_of_cfc_eq_cfc heq hf continuous_const.continuousOn hMpos.isHermitian hz
    simp [f] at hval
  · calc
      M * P = cfc (fun t => t * f t) M := by
        rw [cfc_mul (fun t : ℝ => t) f M continuous_id.continuousOn hf]
        exact congrArg (· * P) (cfc_id' ℝ M hMpos.isHermitian.isSelfAdjoint).symm
      _ = 0 := by
        have hfun : (fun t => t * f t) = fun _ : ℝ => 0 := by
          funext t
          by_cases ht : t = 0 <;> simp [f, ht]
        rw [hfun, cfc_const_zero]

private lemma trace_channelAdjoint_eq_zero_of_annihilator [Nonempty I] (A : Alg I) (T : MatrixMap I J)
    (hpos : PositiveOnConcreteAlgebra A T) {rho : Matrix I I ℂ}
    (hrho : rho ∈ A) (hpd : rho.PosDef) {P : Matrix J J ℂ} (hP : P.PosSemidef)
    (hann : T rho * P = 0) (hAdj : channelAdjoint T P ∈ A) : channelAdjoint T P = 0 := by
  let Y := channelAdjoint T P
  obtain ⟨ε, hε, hεrho⟩ :=
    (CFC.exists_pos_algebraMap_le_iff hpd.isStrictlyPositive.isSelfAdjoint).mpr
      (fun _ hx => hpd.isStrictlyPositive.spectrum_pos hx)
  have horth_pos (X : Matrix I I ℂ) (hX : X ∈ A) (hXpos : X.PosSemidef) :
      (Xᴴ * Y).trace = 0 := by
    let c := ‖X‖ / ε
    have hbound : X ≤ c • rho := calc
      X ≤ algebraMap ℝ (Matrix I I ℂ) ‖X‖ := hXpos.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
      _ = c • algebraMap ℝ (Matrix I I ℂ) ε := by
        simp [Algebra.algebraMap_eq_smul_one, smul_smul, c, div_mul_cancel₀ _ hε.ne']
      _ ≤ c • rho := smul_le_smul_of_nonneg_left hεrho (div_nonneg (norm_nonneg _) hε.le)
    have hmem : c • rho - X ∈ A := A.sub_mem (by rw [← Complex.coe_smul]; exact A.smul_mem hrho _) hX
    have hleft := trace_mul_nonneg_of_posSemidef (hpos X hX hXpos) hP
    have hright := trace_mul_nonneg_of_posSemidef
      (hpos _ hmem (Matrix.le_iff.mp hbound)) hP
    rw [map_sub, ← Complex.coe_smul, map_smul, sub_mul, smul_mul_assoc, hann, smul_zero,
      zero_sub, trace_neg, neg_nonneg] at hright
    rw [← trace_channelAdjoint T, (hpos X hX hXpos).isHermitian.eq]
    exact le_antisymm hright hleft
  have horth_herm (X : Matrix I I ℂ) (hX : X ∈ A) (hXs : IsSelfAdjoint X) :
      (Xᴴ * Y).trace = 0 := by
    let C := algebraMap ℝ (Matrix I I ℂ) ‖X‖
    have hC : C ∈ A := by
      rw [show C = (↑‖X‖ : ℂ) • (1 : Matrix I I ℂ) by
        rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]]
      exact A.smul_mem A.one_mem _
    have hCpos : C.PosSemidef := by
      apply Matrix.nonneg_iff_posSemidef.mp
      change 0 ≤ algebraMap ℝ (Matrix I I ℂ) ‖X‖
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_nonneg (norm_nonneg X) zero_le_one
    have hsub := horth_pos (C - X) (A.sub_mem hC hX) (Matrix.le_iff.mp hXs.le_algebraMap_norm_self)
    rw [conjTranspose_sub, sub_mul, trace_sub, horth_pos C hC hCpos, zero_sub, neg_eq_zero] at hsub
    exact hsub
  have hstarY : star Y ∈ A := A.star_mem' hAdj
  have hrY : (realPart Y : Matrix I I ℂ) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.add_mem hAdj hstarY) _
  have hiY : (imaginaryPart Y : Matrix I I ℂ) ∈ A := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (A.sub_mem hAdj hstarY) _) _
  apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := Y)).mp
  nth_rw 1 [← realPart_add_I_smul_imaginaryPart Y]
  rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, trace_add, trace_smul,
    horth_herm _ hrY (realPart Y).property, horth_herm _ hiY (imaginaryPart Y).property,
    smul_zero, add_zero]

end

theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hmap : AlgebraExtension A B T) (hpos : PositiveOnConcreteAlgebra A T) :
    List.TFAE [
      ∀ rho ∈ A, rho.PosDef → IsUnit (T rho),
      ∃ rho ∈ A, rho.PosDef ∧ IsUnit (T rho),
      FaithfulOn B (channelAdjoint T)] := by
  tfae_have 1 → 2 := fun h => ⟨1, A.one_mem, Matrix.PosDef.one, h 1 A.one_mem Matrix.PosDef.one⟩
  tfae_have 2 → 3 := by
    rintro ⟨rho, hrho, hpd, hu⟩ Y _ hY hzero
    have hTpd := (hpos rho hrho hpd.posSemidef).posDef_iff_isUnit.mpr hu
    apply eq_zero_of_trace_mul_eq_zero hTpd hY
    rw [← hTpd.isHermitian.eq, trace_channelAdjoint T, hzero, mul_zero, trace_zero]
  tfae_have 3 → 1 := by
    intro hf rho hrho hpd
    by_contra hsingular
    obtain ⟨P, hPB, hPpos, hPne, hPann⟩ :=
      exists_posSemidef_annihilator B (hmap.1 rho) (hpos rho hrho hpd.posSemidef) hsingular
    exact hPne (hf P hPB hPpos
      (trace_channelAdjoint_eq_zero_of_annihilator A T hpos hrho hpd hPpos hPann (hmap.2 P)))
  tfae_finish
