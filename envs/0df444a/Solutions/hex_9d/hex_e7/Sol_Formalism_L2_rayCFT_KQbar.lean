-- Prove2me | solution 1 for Formalism.L2.rayCFT_KQbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:54:09.291695+00:00
-- url     : https://prove2.me/submissions/35be6022-3a9c-4859-aa7f-11aaa0e4fad4

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Theorems.hex_92.hex_7f.Thm_Formalism_L2_finrank_KQbar
import Theorems.hex_65.hex_59.Thm_Formalism_L2_sqrtMinusD_mem_KQbar
import Theorems.hex_f8.hex_17.Thm_Formalism_L2_sqrtMinusD_sq_Qbar
import Theorems.hex_88.hex_ad.Thm_Formalism_L2_hostCond_pos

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
theorem _root_.solution (h : NT.RayCFTImQ) : RayCFT (KQbar D jE) (D.host.QS * D.host.q * D.host.d) :=
  h (KQbar D jE) D.host.d _ (finrank_KQbar (D := D) jE) (jE D.host.sqrtMinusD) (sqrtMinusD_mem_KQbar (D := D) jE)
    (sqrtMinusD_sq_Qbar (D := D) jE) D.host.hyp.2.1.pos (hostCond_pos (D := D))
    (Nat.mul_dvd_mul_right
      (((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans D.host.tower_dvd).mul_right D.host.q) D.host.d)
end Formalism.L2
