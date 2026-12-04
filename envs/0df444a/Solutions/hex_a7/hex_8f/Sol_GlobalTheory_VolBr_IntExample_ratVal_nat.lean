-- Prove2me | solution 1 for GlobalTheory.VolBr.IntExample.ratVal_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:20:43.517211+00:00
-- url     : https://prove2.me/submissions/4582fb8c-73d1-4e91-b613-28db87e45d8d

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory GlobalTheory.VolBr
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
open GlobalTheory.VolBr.IntExample
open GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.VolBr.IntExample
theorem _root_.solution {σ : k →+* ℂ} (y : CxPts p σ) (n : ℕ) : ratVal (n : X.functionField) y = n := by
  have h : genericPoint X ∈ (⊤ : X.Opens) := trivial
  have e : (n : X.functionField) = fnOf ⊤ h (n : Γ(X, ⊤)) := (map_natCast _ n).symm
  rw [e, ratVal_fnOf mem_ptsIn_top h, ev_eq mem_ptsIn_top, map_natCast]
end GlobalTheory.VolBr.IntExample
