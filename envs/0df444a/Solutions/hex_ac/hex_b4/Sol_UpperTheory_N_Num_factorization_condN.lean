-- Prove2me | solution 1 for UpperTheory.N.Num.factorization_condN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:27:23.096856+00:00
-- url     : https://prove2.me/submissions/7dc09d95-c71e-4f8d-9fda-9fea1c958956

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (H : D7) {l : ℕ} (hs : l ∈ H.host.small) :
    H.host.condN.factorization l = H.host.QS.factorization l := by
  have h := Nat.mem_primeFactors.1 hs
  have e : H.host.condN = H.host.QS * (H.host.q * H.host.d) := mul_assoc _ _ _
  rw [e, Nat.factorization_eq_of_coprime_left H.host.QS_coprime (Nat.mem_primeFactorsList'.2 h)]
end UpperTheory.N.Num
