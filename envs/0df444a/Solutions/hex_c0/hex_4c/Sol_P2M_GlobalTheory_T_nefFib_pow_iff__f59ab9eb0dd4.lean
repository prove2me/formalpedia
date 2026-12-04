-- Prove2me | solution 1 for P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:19.189673+00:00
-- url     : https://prove2.me/submissions/6a14d270-cfc1-458e-b879-b2fed7f7e238

import Mathlib
import Definitions.hex_9e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Theorems.hex_cd.hex_6c.Thm_GlobalTheory_ArInt_nefFib_pow_iff
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] [Module.Finite ℤ k] (X : Scheme.{0}) (p : X ⟶ Sp k), IsProjOver p → ∀ (L : HermLB p) (m : ℕ), 0 < m → (ArInt.NefFib (L.pow m) ↔ ArInt.NefFib L) := by
  first | exact @GlobalTheory.ArInt.nefFib_pow_iff | exact GlobalTheory.ArInt.nefFib_pow_iff | (intros; apply GlobalTheory.ArInt.nefFib_pow_iff <;> assumption)
end _root_.GlobalTheory.T
