-- Prove2me | solution 1 for Formalism.ExponentWindows.coprimeRat_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:04:40.22291+00:00
-- url     : https://prove2.me/submissions/e96631e9-3979-4170-9d28-b499d3762c75

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_b2.hex_52.Thm_Formalism_ExponentWindows_coprimeRat_mul_left
import Theorems.hex_13.hex_96.Thm_Formalism_ExponentWindows_coprimeRat_one_left
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} {p q : PowerSeries O} (h : CoprimeRat ϖ p q) (n : ℕ) :
    CoprimeRat ϖ (p ^ n) q := by
  induction n with
  | zero => simpa using (coprimeRat_one_left (ϖ := ϖ) (q := q))
  | succ n ih => rw [pow_succ]; exact coprimeRat_mul_left ih h
end Formalism.ExponentWindows
