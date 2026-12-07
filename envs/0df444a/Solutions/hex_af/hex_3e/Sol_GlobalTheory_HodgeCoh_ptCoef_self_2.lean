-- Prove2me | solution 2 for GlobalTheory.HodgeCoh.ptCoef_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:01:27.792315+00:00
-- url     : https://prove2.me/submissions/dc2fdfe6-cb52-44c7-9dc2-0744fcb5bf8a

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X X' X'' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {s'' : X'' ⟶ Sp k''} {σ : k →+* k'} {τ : k' →+* k''}
theorem solution : ptCoef (s := s) (F := OPt s) (σ := RingHom.id k) (fun T ↦ T.x) (fun T ↦ T.w)
    (fun _ _ a ↦ a.2) = CoefMap.id (OPt s) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
