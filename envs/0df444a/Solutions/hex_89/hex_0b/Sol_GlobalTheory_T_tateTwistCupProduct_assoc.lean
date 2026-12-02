-- Prove2me | solution 1 for GlobalTheory.T.tateTwistCupProduct_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:18:09.668532+00:00
-- url     : https://prove2.me/submissions/8f1f667b-5d5f-4ed6-820b-df13117d14c0

import Mathlib
import Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssoc
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssocStatement
import Theorems.hex_75.hex_6a.Thm_GlobalTheory_EtC_CupAssoc_main
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_EtC_SubSub_main
import Theorems.hex_62.hex_bc.Thm_GlobalTheory_EtC_TensLocBij_main
import Theorems.hex_68.hex_03.Thm_GlobalTheory_EtC_TwPairUniq_main
import Theorems.hex_90.hex_a8.Thm_GlobalTheory_EtC_ZcFun_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (E : Spc) {n m k i j l : ℤ} (a : Ht q E n i) (b : Ht q E m j) (c : Ht q E k l), cup q (cup q a b) c = (cup q a (cup q b c)).cast (by ring) (by ring) := by
  first
  | exact @GlobalTheory.EtC.CupAssoc.main
  | exact GlobalTheory.EtC.CupAssoc.main
  | (intros; apply GlobalTheory.EtC.CupAssoc.main <;> assumption)
end _root_.GlobalTheory.T
