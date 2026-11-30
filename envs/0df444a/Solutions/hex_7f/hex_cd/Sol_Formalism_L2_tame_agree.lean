-- Prove2me | solution 1 for Formalism.L2.tame_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:57.135566+00:00
-- url     : https://prove2.me/submissions/f03fcefc-64e7-4103-8b6c-ffcb7527efa1

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N NumberField Polynomial
open Formalism Formalism.L2
open Formalism.L2.NT Formalism.L2.Host
variable (D : D7)
variable {D}
variable {jE : D.host.E →+* Qb}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedTypesCompatibility D jE) (k : Fin 2) (v v' : D.nd.PlG k) (d : ℕ) (hd : 0 < d) (y : D.nd.Om)
    (hy : y ^ (D.host.g k ^ d - 1) = ((D.host.g k : ℕ) : D.nd.Om)) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    redThrough (D.nd.plOm.1 (D.naut.plGw k v)) (T.kv k v) ((D.ntypes.tg k v) y / y) =
      redThrough (D.nd.plOm.1 (D.naut.plGw k v')) (T.kv k v') ((D.ntypes.tg k v') y / y) := by
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  rw [T.tg_tame k v d hd y hy, T.tg_tame k v' d hd y hy]
end Formalism.L2
