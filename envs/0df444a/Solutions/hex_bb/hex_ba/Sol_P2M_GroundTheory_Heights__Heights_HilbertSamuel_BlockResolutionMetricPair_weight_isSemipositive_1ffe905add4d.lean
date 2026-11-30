-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_weight_isSemipositive_1ffe905add4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:47.419486+00:00
-- url     : https://prove2.me/submissions/8a829764-dffb-498d-b030-0abb6fb23656

import Mathlib
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Definitions.hex_3d.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionMetricPair
import Theorems.hex_8b.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_isConeTangent_of_map_9f84d031deb3
import Theorems.hex_0e.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_levi_const_mul_0e3ab50a1ea8
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionMetricPair
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {r : ℕ} (pt : Fin r → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionMetricPair
theorem _root_.solution (A : HermLine ι) (hA : A.a = unitDeg d.k₀) (P0 : Ideal (MRing ι))
    (hP0 : P0 ≤ mCoordIdeal d.y) (hsp : IsSemipositiveRel P0 (mCoordIdeal d.y) A) :
    (weight d pt hcov A hA hsp.1).IsSemipositive := by
  intro l y hy w
  have hU := (mem_atlas_target d pt hcov hy).2
  have hG := analyticAt_lift d pt hcov l l hy hU
  have hmem := d.R.mem (pt l) _ hU
  have hh : ContDiffAt ℝ 2 A.h (d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y)) :=
    (hsp.1.contDiffAt (isOpen_blockNonzero.mem_nhds hmem.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hlog : ContDiffAt ℝ 2 (fun z => Real.log (A.h z))
      (d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y)) := hh.log (A.pos _ hmem.1).ne'
  have hpts : ∀ᶠ y' in 𝓝 y,
      (fun y p => d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y) p) y' ∈ mcPts (mCoordIdeal d.y) := by
    filter_upwards [((atlas d pt hcov).chart l).open_target.mem_nhds hy] with y' hy'
    exact d.R.mem _ _ (mem_atlas_target d pt hcov hy').2
  have hcomp : (weight d pt hcov A hA hsp.1).φ l ∘ ((atlas d pt hcov).chart l).symm =
      (fun z => 2 * Real.log (A.h z)) ∘
        (fun y p => d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y) p) := rfl
  rw [hcomp, levi_comp w hG (contDiffAt_const.mul hlog), levi_const_mul 2 hlog]
  exact mul_nonneg (by norm_num) (hsp.2 _ hmem _ (isConeTangent_of_map hP0 hG hpts w))
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionMetricPair
