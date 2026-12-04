-- Prove2me | solution 1 for GlobalTheory.AnReadModel.topInt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:00.593739+00:00
-- url     : https://prove2.me/submissions/331b204a-d43a-458a-98b6-049b615a6102

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_50.hex_15.Thm_GlobalTheory_CxPts_rv_ne_zero
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_d0.hex_92.Thm_GlobalTheory_WeightFamily_Reading_Isometric_topDens_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.AnReadModel
open GlobalTheory.CxPts GlobalTheory.AnRead
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
namespace GlobalTheory.AnReadModel
theorem _root_.solution [SmoothOfRelativeDimension D p] [SecondCountableTopology (CxPts p σ)] {B : LB Y}
    (K : CanonLB p D) {φ : Weight p σ B} {f : (tens K.bundle B).ι → CxPts p σ → ℂ}
    {R : AnRead p σ D} (hφ : φ.IsSmooth R) (hf : f ∈ R.holSec (tens K.bundle B))
    {j : (tens K.bundle B).ι} {y : CxPts p σ} (h0 : f j y ≠ 0) : 0 < R.topInt K φ f := by
  have hj : y ∈ ptsIn p σ ((tens K.bundle B).U j) := by
    by_contra h; exact h0 (hf.1.2 j y h)
  obtain ⟨a, b⟩ := j
  obtain ⟨ha, hb⟩ := mem_ptsIn_inf.1 hj
  obtain ⟨i, hi⟩ := R.cover y
  set c := R.chart i
  let S := ptsIn p σ (c.U ⊓ K.bundle.U a) ∩ ptsIn p σ (B.U b)
  have hS : IsOpen S := (isOpen_ptsIn _).inter (isOpen_ptsIn _)
  have hc : ContinuousOn (fun v => c.topDens K φ f (c.e.symm v)) (c.e.target ∩ c.e.symm ⁻¹' S) := by
    have h₁ := (holoOn_ev_of_subset (R := R) (c.isFrame.ratio (K.isFrame a)).val
      (inter_subset_left (t := ptsIn p σ (B.U b)))).mul
      ((hf.2 (a, b)).mono
        fun _ hz => mem_ptsIn_inf.2 ⟨(mem_ptsIn_inf.1 hz.1).2, hz.2⟩) i
    have h₂ := (hφ b).mono (inter_subset_right : S ⊆ _) i
    exact (continuousOn_const.mul ((h₁.continuousOn.norm.pow 2).mul h₂.continuousOn.neg.rexp)).congr
      fun v hv => c.topDens_eq K φ hf.1 (c.e.map_target hv.1) (mem_ptsIn_inf.1 hv.2.1).2 hv.2.2
  have hyS : y ∈ S := ⟨mem_ptsIn_inf.2 ⟨c.source_subset hi, ha⟩, hb⟩
  have hpos : 0 < c.topDens K φ f (c.e.symm (c.e y)) := by
    rw [c.e.left_inv hi, c.topDens_eq K φ hf.1 hi ha hb]
    have : c.topCoeff K f a b y ≠ 0 :=
      mul_ne_zero (rv_ne_zero _ _ (c.source_subset hi) ha) h0
    positivity
  have ho := isOpen_over c.e hS
  have hO := hc.isOpen_inter_preimage ho (isOpen_Ioi (a := c.topDens K φ f (c.e.symm (c.e y)) / 2))
  have hA : IsOpen (c.e.source ∩ S) := c.e.open_source.inter hS
  refine lt_of_lt_of_le ?_ (measure_mono (subset_univ (c.e.source ∩ S)))
  rw [R.topMeasure_apply K φ f c hA.measurableSet inter_subset_left, c.e.image_source_inter_eq']
  refine lt_of_lt_of_le ?_ (lintegral_mono_set inter_subset_left (s := (c.e.target ∩ c.e.symm ⁻¹' S) ∩
    (fun v => c.topDens K φ f (c.e.symm v)) ⁻¹' Ioi (c.topDens K φ f (c.e.symm (c.e y)) / 2)))
  refine lt_of_lt_of_le ?_ (setLIntegral_mono' hO.measurableSet
    (f := fun _ => ENNReal.ofReal (c.topDens K φ f (c.e.symm (c.e y)) / 2))
    fun v hv => ENNReal.ofReal_le_ofReal (le_of_lt hv.2))
  rw [setLIntegral_const]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hpos)).ne'
    (hO.measure_pos _ ⟨c.e y, mem_over c.e hi hyS, half_lt_self hpos⟩).ne'
end GlobalTheory.AnReadModel
