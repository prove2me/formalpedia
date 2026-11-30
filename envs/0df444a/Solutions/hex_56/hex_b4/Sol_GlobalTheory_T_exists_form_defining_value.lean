-- Prove2me | solution 1 for GlobalTheory.T.exists_form_defining_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:21:19.791927+00:00
-- url     : https://prove2.me/submissions/204e8147-563b-4c48-94bf-51065296322e

import Mathlib
import Definitions.hex_98.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValue
import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_ac.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValueStatement
import Theorems.hex_f3.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Small_exists_form_hasVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω), Birational y → IsRelevant (mCoordIdeal y) → ∀ (a : K → ℤ) (s : Ω), ∃ h : MRing ι, IsFormOff (mCoordIdeal y) h ∧ ∀ (𝕜 : Type) [Field 𝕜] (z : (Σ k, ι k) → 𝕜), aeval z h ≠ 0 → ∃ w, HasVal y a s z w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal | exact GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal <;> assumption)
end _root_.GlobalTheory.T
