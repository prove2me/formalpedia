-- Prove2me | solution 1 for GlobalTheory.HubLoc.sqrtKur_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:04:01.993627+00:00
-- url     : https://prove2.me/submissions/64d61b82-1d5b-4256-b0bf-4665c9834406

import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SqrtNegPrimeMemKur
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostCompletionLeMaxUnramifiedPadic
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_SqrtUnram_sqrt_neg_prime_mem_Kur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.HubLoc
namespace GlobalTheory.HubLoc
theorem _root_.solution (l : ℕ) [Fact l.Prime] : SqrtKur l := fun p hp h4 hne y hy =>
  GlobalTheory.SqrtUnram.sqrt_neg_prime_mem_Kur l p hp h4 (Ne.symm hne) y hy
end GlobalTheory.HubLoc
