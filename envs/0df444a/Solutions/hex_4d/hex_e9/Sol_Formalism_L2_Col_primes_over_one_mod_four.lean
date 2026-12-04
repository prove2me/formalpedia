-- Prove2me | solution 1 for Formalism.L2.Col.primes_over_one_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:27:20.916909+00:00
-- url     : https://prove2.me/submissions/270d9aa6-1fef-41ed-a673-e6d182709bc2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : ∀ w ∈ (toyPrimes LL hLL).vGs, qOf w % 4 = 1 := by
  intro w hw
  obtain ⟨i, hi⟩ := ciVGs_cases hw
  rw [ciQOf_eq (examplePrimes_ok LL hLL) hi]
  have h4 : toyFirstParameter % 4 = 1 ∧ toySecondParameter % 4 = 1 := by decide +kernel
  fin_cases i
  · exact h4.1
  · exact h4.2
end Formalism.L2.Col
