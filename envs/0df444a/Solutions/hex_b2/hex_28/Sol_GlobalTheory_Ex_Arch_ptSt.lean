-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.ptSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:14:03.599362+00:00
-- url     : https://prove2.me/submissions/1eea782b-bf1b-4d9e-8023-a1f528b52a61

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Theorems.hex_ee.hex_ff.Thm_GlobalTheory_Ex_Arch_Dict_existsUnique_isPt
import Theorems.hex_a1.hex_d8.Thm_GlobalTheory_Ex_Arch_Dict_exists_isPt
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_9d.hex_57.Thm_GlobalTheory_Ex_Arch_Dict_analyticDictionary_isPoint_period_origin
import Theorems.hex_df.hex_b5.Thm_GlobalTheory_Ex_Arch_Dict_isPt_one_iff
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O} (d : Dict N B)
namespace GlobalTheory.Ex.Arch
theorem _root_.solution : PtSt := fun _ _ _ _ _ d =>
  ⟨d.existsUnique_isPt, d.exists_isPt, fun _ _ _ _ h h' => h.add h', d.isPt_one_iff, d.analyticDictionary_isPoint_period_origin⟩
end GlobalTheory.Ex.Arch
