-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_div_of_center_height_le_one__67614b1766be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:20.929386+00:00
-- url     : https://prove2.me/submissions/ad991e04-053a-46f9-b6c5-ffed500cc10b

import Mathlib
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOne
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_5e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOneStatement
import Theorems.hex_31.hex_65.Thm_GlobalTheory_exists_div_of_center_height_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (R : Subring K) [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R K] (E : ValuationSubring K), R ≤ E.toSubring → (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → (∀ r ∈ p, (r : K) ∈ E.nonunits) → ∀ r : R, (r : K) ∈ E.nonunits → r ∈ p) → ∀ e ∈ E, ∃ a ∈ R, ∃ s ∈ R, s⁻¹ ∈ E ∧ e = a / s := by
  first | exact @GlobalTheory.exists_div_of_center_height_le_one | exact GlobalTheory.exists_div_of_center_height_le_one | (intros; apply GlobalTheory.exists_div_of_center_height_le_one <;> assumption)
end _root_.GlobalTheory.T
