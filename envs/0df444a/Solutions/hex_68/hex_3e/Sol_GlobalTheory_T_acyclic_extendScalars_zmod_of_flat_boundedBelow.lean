-- Prove2me | solution 1 for GlobalTheory.T.acyclic_extendScalars_zmod_of_flat_boundedBelow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:05.884667+00:00
-- url     : https://prove2.me/submissions/b81367a0-0a46-4ace-b121-e6a154445902

import Mathlib
import Definitions.hex_a0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicExtendScalarsZmodOfFlatBoundedBelow
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicExtendScalarsZmodOfFlatBoundedBelowStatement
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_EtC_flatExtAcyc_main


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
theorem _root_.solution : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (K : Cx (ZMod Q)) (a : ℤ) [K.IsStrictlyGE a], (∀ n, FlatS (K.X n)) → K.Acyclic → (extCx (ZMod.castHom hq (ZMod q)) K).Acyclic := by
  first | exact @GlobalTheory.EtC.flatExtAcyc.main | exact GlobalTheory.EtC.flatExtAcyc.main | (intros; apply GlobalTheory.EtC.flatExtAcyc.main <;> assumption)
end _root_.GlobalTheory.T
