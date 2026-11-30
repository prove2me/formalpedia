-- Prove2me | solution 1 for GlobalTheory.T.fractionalIdealNorm_eq_finiteIdeleModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:23.557745+00:00
-- url     : https://prove2.me/submissions/85b3cb94-2c97-4030-a345-e934dcab95b1

import Mathlib
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModule
import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_14.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModuleStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_89.hex_be.Thm_GlobalTheory_LatVal_nrm_eq_modF_of_isInvIdealOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] (t : (Af K)ˣ) (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (h : IsInvIdealOf t 𝔞), nrm 𝔞 = modF t := by
  first | exact @GlobalTheory.LatVal.nrm_eq_modF_of_isInvIdealOf | exact GlobalTheory.LatVal.nrm_eq_modF_of_isInvIdealOf | (intros; apply GlobalTheory.LatVal.nrm_eq_modF_of_isInvIdealOf <;> assumption)
end _root_.GlobalTheory.T
