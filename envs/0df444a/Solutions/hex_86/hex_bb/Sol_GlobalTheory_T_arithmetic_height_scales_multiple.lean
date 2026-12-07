-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_height_scales_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:53.470866+00:00
-- url     : https://prove2.me/submissions/e20d13cf-9fd4-44c0-891a-900860d3c5bb

import Mathlib
import Definitions.hex_04.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightScalesMultiple
import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_fc.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightScalesMultipleStatement
import Theorems.hex_d4.hex_56.Thm_GlobalTheory_PtHtComb_height_comb_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HermLB GlobalTheory.ArInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CycleHeights → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D →
    ∀ (ι : Type) [Fintype ι] (L : ι → HermLB p) (n : ι → ℤ) (m : ℕ) (h h' : X → ℝ),
    (comb L n).IsArithHeight h → (comb L (fun i => (m : ℤ) * n i)).IsArithHeight h' →
    ∀ x : X, ArInt.IsAlgPt x → h' x = m * h x := by
  first | exact @GlobalTheory.PtHtComb.height_comb_mul | exact GlobalTheory.PtHtComb.height_comb_mul | (intros; apply GlobalTheory.PtHtComb.height_comb_mul <;> assumption)
end _root_.GlobalTheory.T
