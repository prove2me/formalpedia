-- Prove2me | solution 1 for GlobalTheory.FieldBCModel.evR_rulBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:47.359566+00:00
-- url     : https://prove2.me/submissions/c60455a2-7d4d-4161-a71d-023d0468f6cb

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecBCIffSecBCTest
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Theorems.hex_fb.hex_05.Thm_GlobalTheory_FieldBCModel_wd
import Theorems.hex_f5.hex_71.Thm_GlobalTheory_FieldBCModel_fromT_res
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_be.hex_f1.Thm_GlobalTheory_SecFieldCompare_frMap_res_iff
import Theorems.hex_09.hex_ee.Thm_GlobalTheory_SecFieldCompare_fromT_of_res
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
theorem _root_.solution (hle : c.F ≤ c'.F) {f : Rul Xo c} (hf : Natural c f) {S : Type} [CommRing S] [Algebra c.F S]
    [Algebra c'.F S] (h : AlgOver c c' hle S) (y : FrPt Xo c' S) :
    evR Xo c' (rulBC hle f) y = evR Xo c f (y.res hle h) := by
  by_cases hy : FromT y
  · obtain ⟨q, φ, y₀, h₀, e⟩ := evR_spec hy
    letI := resAlg hle q.R
    rw [e, evR_map (wd c) hf (fromT_res hle q (fun _ => rfl) y₀)
      ((GlobalTheory.SecFieldCompare.frMap_res_iff hle (fun _ => rfl) h φ y₀ y).2 h₀)]
    rfl
  · rw [evR_not hy, evR_not fun h' => hy (GlobalTheory.SecFieldCompare.fromT_of_res hle
      (hasBC_of GlobalTheory.abelianSchemeLaws_all.1.secBaseChange) h y h')]
end GlobalTheory.FieldBCModel
