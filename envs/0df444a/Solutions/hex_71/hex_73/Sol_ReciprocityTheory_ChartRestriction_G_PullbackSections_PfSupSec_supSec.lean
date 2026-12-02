-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfSupSec.supSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:18:33.439236+00:00
-- url     : https://prove2.me/submissions/3e14a53c-0f7a-4601-a981-b0a3a707ac1f

import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGen
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_54.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExtProof
import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_c3.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupSec
import Theorems.hex_30.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupSec_sec_mem
import Theorems.hex_49.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupSec_thetaSectionPointwiseNormSq_eq
import Theorems.hex_c8.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupSec_symmetricMeasure_l2Norm_eq_resolutionL2
import Theorems.hex_48.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_I2_Ext_all
import Theorems.hex_93.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_I2_gSup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfSupSec
open NumberField ReciprocityTheory.ChartRestriction.G.I2 MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfSupSec
theorem _root_.solution : SupSecSt := by
  unfold SupSecSt
  intro E' _ _ _ X s hs v
  have h := gSup Ext.all.1 (Idx X.dim) (toGT X) 1 le_rfl _ (sec_mem X hs) (v 0)
  have hla : (toGT X).la1 = X.la1 := rfl
  rw [thetaSectionPointwiseNormSq_eq, symmetricMeasure_l2Norm_eq_resolutionL2]
  simpa [hla] using h
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfSupSec
