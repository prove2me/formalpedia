-- Prove2me | solution 1 for GlobalTheory.UpCoordCompare.map_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:56:07.926026+00:00
-- url     : https://prove2.me/submissions/af5a65ab-0b17-4df9-ad8c-a4040739b4b9

import Mathlib
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ExhaustionFrames
import Definitions.hex_6e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeadingBlockLowerEntriesToBlockCoords
import Theorems.hex_df.hex_67.Thm_GlobalTheory_UpCoordCompare_contDiff_toEntries
import Theorems.hex_34.hex_b8.Thm_GlobalTheory_UpCoordCompare_contDiff_ofEntries
import Theorems.hex_8e.hex_cc.Thm_GlobalTheory_UpCoordCompare_measurePreserving_toEntries
import Theorems.hex_39.hex_86.Thm_GlobalTheory_UpCoordCompare_toEntries_mem_OmF_iff
import Theorems.hex_87.hex_c7.Thm_GlobalTheory_UpCoordCompare_densF_toEntries
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UpCoordCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.ExhaustionFrames
open scoped Matrix ComplexOrder ContDiff
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.UpCoordCompare
theorem _root_.solution (x0 : Base X) : Measure.map (toEntries X) (mu X x0) = muF X x0.1 := by
  let e : V (nd X) ≃ᵐ V (nd X) :=
    { coordEquiv X with
      measurable_toFun := (contDiff_toEntries X).continuous.measurable
      measurable_invFun := (contDiff_ofEntries X).continuous.measurable }
  have hpre : Om X = toEntries X ⁻¹' OmF X x0.1 := by
    ext z; exact (toEntries_mem_OmF_iff X x0 z).symm
  have hmp : MeasurePreserving e (volume.restrict (Om X)) (volume.restrict (OmF X x0.1)) := by
    rw [hpre]
    exact (measurePreserving_toEntries X).restrict_preimage (ExF.isOpen_OmF X x0.1).measurableSet
  show Measure.map e (mu X x0) = _
  ext s hs
  rw [e.map_apply, mu, muF, withDensity_apply _ hs, withDensity_apply _ (e.measurable hs),
    ← (hmp.restrict_preimage hs).lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun z => ?_
  rw [← densF_toEntries]
  rfl
end GlobalTheory.UpCoordCompare
