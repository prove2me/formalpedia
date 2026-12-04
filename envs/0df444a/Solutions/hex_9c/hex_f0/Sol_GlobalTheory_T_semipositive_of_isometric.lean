-- Prove2me | solution 1 for GlobalTheory.T.semipositive_of_isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:22.535166+00:00
-- url     : https://prove2.me/submissions/2fc05bab-7045-42f8-a09c-dd37c3277ec4

import Mathlib
import Definitions.hex_d1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveOfIsometric
import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveOfIsometricStatement
import Theorems.hex_61.hex_cf.Thm_GlobalTheory_HermLB_Isometric_semiPos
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
theorem _root_.solution : ∀ {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} (L M : GlobalTheory.HermLB p) (D : ℕ), L.Isometric M → L.SemiPos D → M.SemiPos D := by
  first | exact @GlobalTheory.HermLB.Isometric.semiPos | exact GlobalTheory.HermLB.Isometric.semiPos | (intros; apply GlobalTheory.HermLB.Isometric.semiPos <;> assumption)
end _root_.GlobalTheory.T
