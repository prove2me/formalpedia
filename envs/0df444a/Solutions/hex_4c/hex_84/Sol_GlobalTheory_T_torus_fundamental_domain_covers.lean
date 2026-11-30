-- Prove2me | solution 1 for GlobalTheory.T.torus_fundamental_domain_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:03.666478+00:00
-- url     : https://prove2.me/submissions/bd6664cf-b52c-456e-9100-cc811a491a36

import Mathlib
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCoversStatement
import Theorems.hex_64.hex_95.Thm_GlobalTheory_FundDom_fund_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ), (A.map Complex.im).det ≠ 0 → ∀ z : Fin g → ℂ, ∃ x ∈ Set.Icc (0 : Fl g) 1, ∃ l ∈ stdLat g, z = per A x + per A l := by
  first | exact @GlobalTheory.FundDom.fund_dom | exact GlobalTheory.FundDom.fund_dom | (intros; apply GlobalTheory.FundDom.fund_dom <;> assumption)
end _root_.GlobalTheory.T
