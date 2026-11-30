-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBumpReal_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:09.53031+00:00
-- url     : https://prove2.me/submissions/5cfc5198-0875-40dd-857d-28dfa6e8c168

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ x : ℝ in Set.Ioi a, scaledBracketBumpReal 3 s x =
      (1 / 2 : ℝ) * s * scaledBracketBumpReal 2 s a := by
  let F : ℝ → ℝ := fun x => -(1 / 2 : ℝ) * (1 + s⁻¹ * x) ^ (-2 : ℝ)
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt F (scaledBracketBumpReal 3 s x) x := by
    intro x hx
    have hx0 : 0 ≤ x := ha.trans hx
    have hbase : 0 < 1 + s⁻¹ * x := by
      have hsInv : 0 < s⁻¹ := inv_pos.mpr hs
      nlinarith
    have hlin : HasDerivAt (fun t : ℝ => 1 + s⁻¹ * t) s⁻¹ x := by
      simpa [mul_comm, add_comm] using ((hasDerivAt_id x).const_mul s⁻¹).const_add 1
    have hpow : HasDerivAt (fun t : ℝ => (1 + s⁻¹ * t) ^ (-2 : ℝ))
        ((-2 : ℝ) * (1 + s⁻¹ * x) ^ ((-2 : ℝ) - 1) * s⁻¹) x := by
      convert hlin.rpow_const (Or.inl hbase.ne') using 1; ring
    have hF := hpow.const_mul (-(1 / 2 : ℝ))
    change HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (1 + s⁻¹ * t) ^ (-2 : ℝ)) _ x at hF
    convert hF using 1
    · unfold scaledBracketBumpReal
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) hx0)]
      have hsInv : 0 < s⁻¹ := inv_pos.mpr hs
      norm_num
      ring
  have hlim : Tendsto F atTop (nhds 0) := by
    dsimp [F]
    have harg : Tendsto (fun x : ℝ => 1 + s⁻¹ * x) atTop atTop := by
      have harg' : Tendsto (fun x : ℝ => s⁻¹ * x + 1) atTop atTop :=
        (tendsto_id.const_mul_atTop (inv_pos.mpr hs)).atTop_add tendsto_const_nhds
      simpa [mul_comm, add_comm] using harg'
    have hpow := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))).comp harg
    have hmul :=
      (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => -(1 / 2 : ℝ)) atTop (nhds (-(1 / 2 : ℝ)))).mul hpow
    simpa only [Function.comp_apply, mul_zero] using hmul
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv
    (aux_integrable_scaledBracketBumpReal 3 s (by norm_num) hs).integrableOn
    hlim
  change (∫ x in Set.Ioi a, scaledBracketBumpReal 3 s x) = _
  rw [hmain]
  dsimp [F]
  unfold scaledBracketBumpReal
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) ha)]
  let Q : ℝ := (1 + s⁻¹ * a) ^ (-2 : ℝ)
  change 0 - -(1 / 2 : ℝ) * Q = (1 / 2 : ℝ) * s * (s⁻¹ * Q)
  field_simp [hs.ne']
  ring
end Auto.aux_caseTwo
