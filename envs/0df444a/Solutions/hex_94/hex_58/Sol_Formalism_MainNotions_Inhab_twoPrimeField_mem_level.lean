-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_mem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:04:17.821907+00:00
-- url     : https://prove2.me/submissions/268e6371-cc2f-4cb6-adf8-0ae6e0e0fdfb

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_Inhab_twoPrimeField_mem_level_of_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {T : ℕ} (h : T ∈ ex) (hc : Nat.Coprime T B.QS) : T ∈ (host2 B u0 ex).levelPrimes :=
  twoPrimeField_mem_level_of_coprime B u0 ex h hc
end Formalism.MainNotions.Inhab
