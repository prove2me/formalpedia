-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_lintegral_dens_trans_0b9dbcf83e43
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:51.779878+00:00
-- url     : https://prove2.me/submissions/20f109ed-678d-4bab-9ed3-f50431814b6a

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Theorems.hex_9c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_source_eq_49befebfdac6
import Theorems.hex_cc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e
import Theorems.hex_ca.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_analytic_955ba0bd93b0
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_fc.hex_7b.Thm_ReciprocityTheory_AnForm_A_lintegral_image_eq_lintegral_normSq_det_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
theorem _root_.solution (dV : SmoothVolume A) (j k : Fin A.n)
    (f : (Fin D → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y in ((A.chart j).symm.trans (A.chart k)).source, f y * ENNReal.ofReal (dV.dens j y) =
      ∫⁻ y in ((A.chart j).symm.trans (A.chart k)).source,
        ENNReal.ofReal (Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det) *
          (f y * ENNReal.ofReal (dV.dens k (((A.chart j).symm.trans (A.chart k)) y))) := by
  classical
  set T := (A.chart j).symm.trans (A.chart k) with hT
  set S := (A.chart j).source ∩ (A.chart k).source with hS
  have hSo : IsOpen S := (A.chart j).open_source.inter (A.chart k).open_source
  have hSm : MeasurableSet S := hSo.measurableSet
  set p : X → Fin D → ℂ := S.piecewise (A.chart j) (fun _ => 0) with hp
  have hpm : Measurable p :=
    ContinuousOn.measurable_piecewise ((A.chart j).continuousOn.mono inter_subset_left)
      continuousOn_const hSm
  set g : X → ℝ≥0∞ := S.indicator (fun x => f (p x)) with hg
  have hgm : Measurable g := (hf.comp hpm).indicator hSm
  have hsame : ∀ i, (A.chart i).source ∩ S = S → ∫⁻ x in (A.chart i).source, g x ∂dV.μ =
      ∫⁻ x in S, f (p x) ∂dV.μ := by
    intro i hi
    rw [hg, lintegral_indicator hSm, Measure.restrict_restrict hSm, inter_comm, hi]
  have hL := dV.chart_lintegral j g hgm
  have hR := dV.chart_lintegral k g hgm
  rw [hsame j (inter_eq_right.2 inter_subset_left)] at hL
  rw [hsame k (inter_eq_right.2 inter_subset_right)] at hR
  have hTsrc := trans_source_eq (A := A) j k
  have hTtgt := trans_target_eq (A := A) j k
  have hLe : ∫⁻ y in (A.chart j).target, g ((A.chart j).symm y) * ENNReal.ofReal (dV.dens j y) =
      ∫⁻ y in T.source, f y * ENNReal.ofReal (dV.dens j y) := by
    have hsub : T.source ⊆ (A.chart j).target := hTsrc ▸ inter_subset_left
    conv_rhs => rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict T.open_source.measurableSet,
      ← lintegral_indicator T.open_source.measurableSet]
    refine setLIntegral_congr_fun (A.chart j).open_target.measurableSet fun y hy => ?_
    have hyj : (A.chart j).symm y ∈ (A.chart j).source := (A.chart j).map_target hy
    by_cases hk : (A.chart j).symm y ∈ (A.chart k).source
    · have hyT : y ∈ T.source := by rw [hTsrc]; exact ⟨hy, hk⟩
      simp [hg, hp, Set.indicator_of_mem hyT, Set.indicator_of_mem (show (A.chart j).symm y ∈ S
        from ⟨hyj, hk⟩), Set.piecewise_eq_of_mem _ _ _ (show (A.chart j).symm y ∈ S from ⟨hyj, hk⟩),
        (A.chart j).right_inv hy]
    · have hyT : y ∉ T.source := by rw [hTsrc]; exact fun h => hk h.2
      simp [hg, Set.indicator_of_notMem hyT, Set.indicator_of_notMem
        (show (A.chart j).symm y ∉ S from fun h => hk h.2)]
  have hRe : ∫⁻ z in (A.chart k).target, g ((A.chart k).symm z) * ENNReal.ofReal (dV.dens k z) =
      ∫⁻ z in T.target, f (T.symm z) * ENNReal.ofReal (dV.dens k z) := by
    have hsub : T.target ⊆ (A.chart k).target := hTtgt ▸ inter_subset_left
    conv_rhs => rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict T.open_target.measurableSet,
      ← lintegral_indicator T.open_target.measurableSet]
    refine setLIntegral_congr_fun (A.chart k).open_target.measurableSet fun z hz => ?_
    have hzk : (A.chart k).symm z ∈ (A.chart k).source := (A.chart k).map_target hz
    by_cases hj : (A.chart k).symm z ∈ (A.chart j).source
    · have hzT : z ∈ T.target := by rw [hTtgt]; exact ⟨hz, hj⟩
      rw [Set.indicator_of_mem hzT]
      simp [hg, hp, hT, Set.indicator_of_mem (show (A.chart k).symm z ∈ S
        from ⟨hj, hzk⟩), Set.piecewise_eq_of_mem _ _ _ (show (A.chart k).symm z ∈ S from ⟨hj, hzk⟩),
        OpenPartialHomeomorph.coe_trans_symm]
    · have hzT : z ∉ T.target := by rw [hTtgt]; exact fun h => hj h.2
      simp [hg, Set.indicator_of_notMem hzT, Set.indicator_of_notMem
        (show (A.chart k).symm z ∉ S from fun h => hj h.1)]
  rw [← hLe, ← hL, hR, hRe, ← T.image_source_eq_target,
    lintegral_image_eq_lintegral_normSq_det_mul T T.source T.open_source (trans_analytic j k)
      T.injOn]
  refine setLIntegral_congr_fun T.open_source.measurableSet fun y hy => ?_
  simp only [T.left_inv hy]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
