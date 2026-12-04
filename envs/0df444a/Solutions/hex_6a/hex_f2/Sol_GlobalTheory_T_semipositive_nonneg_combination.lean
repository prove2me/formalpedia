-- Prove2me | solution 1 for GlobalTheory.T.semipositive_nonneg_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:25.805283+00:00
-- url     : https://prove2.me/submissions/edc3728e-cfd5-41d7-a176-59a6336c8f67

import Mathlib
import Definitions.hex_b5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombination
import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombinationStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} (ι : Type) [Fintype ι] (L : ι → GlobalTheory.HermLB p) (n : ι → ℤ) (D : ℕ), (∀ i, (L i).SemiPos D) → (∀ i, 0 ≤ n i) → (GlobalTheory.ArInt.comb L n).SemiPos D := by
  first | exact @GlobalTheory.ArInt.semiPos_comb | exact GlobalTheory.ArInt.semiPos_comb | (intros; apply GlobalTheory.ArInt.semiPos_comb <;> assumption)
end _root_.GlobalTheory.T
