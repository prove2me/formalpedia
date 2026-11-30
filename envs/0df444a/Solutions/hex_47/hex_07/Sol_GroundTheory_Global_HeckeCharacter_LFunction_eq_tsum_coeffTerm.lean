-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.LFunction_eq_tsum_coeffTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:06:04.945009+00:00
-- url     : https://prove2.me/submissions/ff14385b-996e-4bf5-aec5-87abfaab1e4c

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f2.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableAbsNormRpowInv
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Theorems.hex_b9.hex_01.Thm_GroundTheory_Global_HeckeCharacter_hasSum_term_LCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain WithZero FractionalIdeal Function Ideal
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.HeckeCharacter
variable {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = ∑' I, χ.coeffTerm s I :=
  (χ.hasSum_term_LCoeff hs).tsum_eq
end GroundTheory.Global.HeckeCharacter
