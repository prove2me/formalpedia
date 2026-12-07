-- Prove2me | solution 2 for GlobalTheory.HodgeCoh.algebraMap_resAlg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:19:17.73842+00:00
-- url     : https://prove2.me/submissions/02528bf8-8002-49dd-b096-d9ea9807e616

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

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
theorem solution (σ : k →+* k') (B : CommAlgCat.{0} k') :
    algebraMap k (resAlg σ B) = (algebraMap k' B).comp σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
