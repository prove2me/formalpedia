-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.klt_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:38.670614+00:00
-- url     : https://prove2.me/submissions/d3772797-014e-4e59-80fb-e0089fa4fa38

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_aa.hex_7b.Thm_GlobalTheory_FieldPair_Model_not_contains_top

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution (η : Forms c n) (φ : K →₀ ℚ) : Klt c n ⊤ η φ ↔ η ≠ 0 ∧ φ 0 = 0 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun E hE => (not_contains_top E hE).elim⟩⟩
end GlobalTheory.FieldPair.Model
