-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_weight_isSemipositive_318eddbdc83a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:19.297789+00:00
-- url     : https://prove2.me/submissions/a9fffda7-8f0a-4032-8344-00dbb8a5c7dd

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
import Theorems.hex_0e.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isConeTangent_of_map_de65d630819b
import Theorems.hex_eb.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_levi_const_mul_679d195fa6c3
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {m : ℕ} (pt : Fin m → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
theorem _root_.solution : (weight d pt hcov).IsSemipositive := by
  intro l y hy w
  have hU := (mem_atlas_target d pt hcov hy).2
  have hG := analyticAt_lift d pt hcov l l hy hU
  have hmem := d.R.mem (pt l) _ hU
  have hh : ContDiffAt ℝ 2 d.A.h (d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y)) :=
    (d.semipos.1.contDiffAt (isOpen_blockNonzero.mem_nhds hmem.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hlog : ContDiffAt ℝ 2 (fun z => Real.log (d.A.h z))
      (d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y)) := hh.log (d.A.pos _ hmem.1).ne'
  have hpts : ∀ᶠ y' in 𝓝 y,
      (fun y p => d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y) p) y' ∈ mcPts (mCoordIdeal d.y) := by
    filter_upwards [((atlas d pt hcov).chart l).open_target.mem_nhds hy] with y' hy'
    exact d.R.mem _ _ (mem_atlas_target d pt hcov hy').2
  have hcomp : (weight d pt hcov).φ l ∘ ((atlas d pt hcov).chart l).symm =
      (fun z => 2 * Real.log (d.A.h z)) ∘
        (fun y p => d.R.lift (pt l) (((atlas d pt hcov).chart l).symm y) p) := rfl
  rw [hcomp, levi_comp w hG (contDiffAt_const.mul hlog), levi_const_mul 2 hlog]
  exact mul_nonneg (by norm_num) (d.semipos.2 _ hmem _ (isConeTangent_of_map d.normalForm_baseLattice_le_dualSpan_sup_line hG hpts w))
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
