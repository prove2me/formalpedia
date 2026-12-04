-- Prove2me | solution 1 for GlobalTheory.FieldBCModel.rulBC_mem_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:02:50.793428+00:00
-- url     : https://prove2.me/submissions/5dc175b5-5543-4b4f-91e9-79ebb5b1b7ab

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecBCIffSecBCTest
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Theorems.hex_f5.hex_71.Thm_GlobalTheory_FieldBCModel_fromT_res
import Theorems.hex_45.hex_82.Thm_GlobalTheory_FieldBCModel_rulBC_natural
import Theorems.hex_4c.hex_60.Thm_Formalism_L2_Pj_borChartF_of_cover
import Theorems.hex_48.hex_b5.Thm_Formalism_L2_Pj_wtAll_of_borChart
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_71.hex_ad.Thm_GlobalTheory_Frames_chartCoverF_of_secBaseChange
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.FieldBCModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map hasBC_of)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.FieldBCModel
theorem _root_.solution (hle : c.F ≤ c'.F) {a} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) :
    rulBC hle f ∈ sec Xo c' a n := by
  refine ⟨rulBC_natural hle hf.1, fun p t y y' h => ?_⟩
  letI := resAlg hle p.R
  exact wtAll_of_borChart (borChartF_of_cover (GlobalTheory.Frames.chartCoverF_of_secBaseChange
    GlobalTheory.abelianSchemeLaws_all.1.secBaseChange E H Dw l Xo c)) (ex Dw a n) hf.1 hf.2 _ _ _ _
    (fromT_res hle p (fun _ => rfl) y) (fromT_res hle p (fun _ => rfl) y') h
end GlobalTheory.FieldBCModel
