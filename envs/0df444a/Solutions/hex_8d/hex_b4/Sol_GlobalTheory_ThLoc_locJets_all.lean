-- Prove2me | solution 1 for GlobalTheory.ThLoc.locJets_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:42.80201+00:00
-- url     : https://prove2.me/submissions/5e438351-6a5d-4d2d-84ec-0906f06aa340

import Mathlib
import Definitions.hex_c1.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FourthPowerTheta
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocJetsAll
import Theorems.hex_03.hex_b8.Thm_Formalism_ELL_jetsTwo
import Theorems.hex_b1.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_ShapeDiagramLemmas_shape
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_ThLoc_LocJets_jetsOdd
import Theorems.hex_71.hex_62.Thm_GlobalTheory_ThLoc_LocJets_jetsTwo
import Theorems.hex_ef.hex_d4.Thm_GlobalTheory_ThLoc_LocJets_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThLoc
namespace GlobalTheory.ThLoc
theorem _root_.solution :
    Formalism.L2.Th1.GD.IntOpLoc ∧ Formalism.L2.Th1.GD.IntOpTwoLoc ∧
      (Formalism.L2.Th1.GD.EmbSep → Formalism.L2.Th1.GD.ShapeEigenLoc) :=
  ⟨LocJets.jetsOdd, LocJets.jetsTwo, LocJets.shape⟩
end GlobalTheory.ThLoc
