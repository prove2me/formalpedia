-- Prove2me | solution 1 for Formalism.ExponentWindows.coprimeRat_pow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:33:10.88934+00:00
-- url     : https://prove2.me/submissions/19c7b43f-af1d-413c-ab8c-9588705890be

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_a8.hex_6a.Thm_Formalism_ExponentWindows_coprimeRat_symm
import Theorems.hex_b0.hex_e7.Thm_Formalism_ExponentWindows_coprimeRat_pow_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} {p q : PowerSeries O} (h : CoprimeRat ϖ p q) (m n : ℕ) :
    CoprimeRat ϖ (p ^ m) (q ^ n) :=
  coprimeRat_symm (coprimeRat_pow_left (coprimeRat_symm (coprimeRat_pow_left h m)) n)
end Formalism.ExponentWindows
