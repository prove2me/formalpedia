-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:12:44.230052+00:00
-- url     : https://prove2.me/submissions/19ea15a2-dc67-4691-8942-cc92275fe7e9

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {B : Type} [CommRing B]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (Q : PDPoly B) (n : ℕ) : Q.e (n + 1) ∈ Q.aug := Ideal.subset_span ⟨n, rfl⟩
end FubiniStudyChowHeightFormula₂.Adr
