-- Prove2me | solution 1 for GlobalTheory.CharValCompare.charValAtT_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:40.347022+00:00
-- url     : https://prove2.me/submissions/5fbecfda-7ede-4cb9-a614-1fe35cc8ef54

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_b0.hex_9f.Thm_GlobalTheory_CharValCompare_partA_iff
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_CharValCompare_partBChi_of_partB
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_CharValCompare_partB_iff
import Theorems.hex_3c.hex_12.Thm_GlobalTheory_CharValCompare_partC_iff
import Theorems.hex_f0.hex_a9.Thm_GlobalTheory_CharValCompare_partD_iff
import Theorems.hex_91.hex_53.Thm_GlobalTheory_CharValCompare_unram_iff
import Theorems.hex_63.hex_0d.Thm_GlobalTheory_CharValCompare_exists_isSel
import Theorems.hex_ad.hex_fd.Thm_GlobalTheory_CharValCompare_unrTG_one
import Theorems.hex_9e.hex_d6.Thm_GlobalTheory_CharValCompare_exists_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.CharValCompare
theorem _root_.solution : CharacterValuation.CharValAtT ↔ CharValuationsInK := by
  constructor
  · intro h Z hZ D s hs hσ χ hχ hK u
    obtain ⟨h1, h2, h3⟩ := h Z D s χ u hZ hs hσ hχ hK
    refine ⟨(partA_iff hZ hs hχ hK u).1 h1, fun sel hsel S mu hmu m0 eta ht cst hc => ?_⟩
    have h4 := h3 m0 eta ht sel hsel S mu ((unram_iff u).2 hmu).1 ((unram_iff u).2 hmu).2 cst hc
    have h5 := (partB_iff hZ hs hK u).1 fun w hw => ⟨h2 w hw, fun i => ((h4 i).1 w hw).1⟩
    exact ⟨h5.1, h5.2, (partC_iff hZ hs hχ hK u).1 fun w hw i => ((h4 i).1 w hw).2, (partD_iff hs hχ hK).1 fun i => (h4 i).2⟩
  · intro h Z D s χ u hZ hs hσ hχ hK
    obtain ⟨h1, h2⟩ := h Z hZ D s hs hσ χ hχ hK u
    refine ⟨(partA_iff hZ hs hχ hK u).2 h1, ?_, fun m0 eta ht sel hsel S mu hT hg cst hc i => ?_⟩
    · obtain ⟨m0, eta, ht⟩ := hZ.hecke
      obtain ⟨sel, hsel⟩ := exists_isSel Z.X
      obtain ⟨cst, hc⟩ := exists_cst hZ ht sel (1 : Tup Z.X.F Z.X.E Z.X.K ∅)
      exact partBChi_of_partB hZ hs hK (h2 sel hsel ∅ 1 (unrTG_one u) m0 eta ht cst hc).1
    · obtain ⟨b1, b2, b3, b4⟩ := h2 sel hsel S mu ((unram_iff u).1 ⟨hT, hg⟩) m0 eta ht cst hc
      exact ⟨fun w hw => ⟨((partB_iff hZ hs hK u).2 ⟨b1, b2⟩ w hw).2 i, (partC_iff hZ hs hχ hK u).2 b3 w hw i⟩,
        (partD_iff hs hχ hK).2 b4 i⟩
end GlobalTheory.CharValCompare
