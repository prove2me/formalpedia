-- Prove2me | solution 1 for positiveMeanHalflineKilledOccupationAboveStartV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:58:01.437142+00:00
-- url     : https://prove2.me/submissions/357fb30f-7341-4f44-9c90-542f72562fd5

import Mathlib
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4a.hex_ad.Thm_Kyprianou_Ch08_StageB_p2m88_halfline_occupation_set_identity
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (m : ℝ)
    (hI : Integrable (D.X 1) P) (hM : (∫ w, D.X 1 w ∂P) = m) (hm : 0 < m)
    (x : ℝ) (hx : 0 ≤ x) (A : Set ℝ) (hA : MeasurableSet A) (hAx : A ⊆ Ioi x) :
    (∫⁻ t : NNReal, P {w | (t : WithTop NNReal) < tauMinus (shifted D.X x) 0 w ∧
        shifted D.X x t w ∈ A} ∂positiveTimeLebesgue) =
      ENNReal.ofReal ((1 - downExpectation P D.X 0 x) / m) * volume A := by
  obtain ⟨ψ,W,hψ,hW,_,hDown,_,_⟩ := source_result8_1_v2 Ω P D
  let M (q : ℝ) := ∫ w, Real.exp (q*D.X 1 w) ∂P
  have he (q : ℝ) (hq : 0 ≤ q) : ψ q = Real.log (M q) := by
    simpa only [M,NNReal.coe_one,div_one,SpectrallyNegativeModel.toData] using (hψ q 1 hq zero_lt_one).2
  have h0 : M 0 = 1 := by simp [M]
  have hψ0 : ψ 0 = 0 := by rw [he 0 le_rfl,h0,Real.log_one]
  have hMG := Kyprianou.Ch06.finiteMeanRightMGFSlope P (D.X 1) hI
    (by simpa only [one_mul,SpectrallyNegativeModel.toData] using (hψ 1 1 zero_le_one zero_lt_one).1)
  rw [hM] at hMG
  have hder : HasDerivWithinAt M m (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mpr
    simpa only [slope_fun_def_field,h0,sub_zero,M] using hMG
  have hlog : HasDerivWithinAt (fun q => Real.log (M q)) m (Ioi 0) 0 := by
    simpa only [h0,inv_one,one_mul,div_one] using hder.log (by rw [h0]; norm_num)
  have hSlope : HasPositiveFiniteRightPsiSlope ψ m := by
    refine ⟨hm,?_⟩
    have hl := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hlog
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [slope_def_field,he q (show 0 < q from hq).le,h0,hψ0]
  have hψp (q : ℝ) (hq : 0 < q) : 0 < ψ q := by
    have hIe : Integrable (fun w => Real.exp (q*D.X 1 w)) P := (hψ q 1 hq.le zero_lt_one).1
    have hIi : Integrable (fun w => 1 + q*D.X 1 w) P := (integrable_const _).add (hI.const_mul _)
    have hle : (∫ w, 1 + q*D.X 1 w ∂P) ≤ M q := by
      apply integral_mono hIi hIe
      intro w
      linarith [Real.add_one_le_exp (q*D.X 1 w)]
    rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,integral_const_mul,hM] at hle
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hle
    exact (he q hq.le).symm ▸ Real.log_pos ((lt_add_of_pos_right (1:ℝ) (mul_pos hq hm)).trans_le hle)
  have hr := (hW 0 le_rfl).1
  have hPhi : Phi ψ 0 = 0 := by
    rcases hr.2.1 with ⟨hn,he'⟩
    by_contra hne
    exact (hψp _ (lt_of_le_of_ne hn (Ne.symm hne))).ne' he'
  have hcal : W 0 x = (1 - downExpectation P D.X 0 x) / m := by
    have hz := hDown x m hSlope
    apply (eq_div_iff hm.ne').mpr
    linarith only [hz,mul_comm m (W 0 x)]
  have hok := p2m88_halfline_occupation_set_identity Ω P D ψ W hψ hW 0 x le_rfl hx A hA
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul] at hok
  rw [← hok,withDensity_apply _ hA]
  have hAc : A ⊆ Ici (0:ℝ) := fun y hy => hx.trans (hAx hy).le
  rw [Measure.restrict_restrict hA,inter_eq_left.mpr hAc]
  calc
    _ = ∫⁻ _ in A, ENNReal.ofReal (W 0 x) ∂volume := by
      apply setLIntegral_congr_fun hA
      intro y hy
      have hy' : x < y := hAx hy
      simp [killedHalflineDensity,hPhi,(hW 0 le_rfl).2.1 (x-y) (sub_neg.mpr hy')]
    _ = _ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,hcal]
