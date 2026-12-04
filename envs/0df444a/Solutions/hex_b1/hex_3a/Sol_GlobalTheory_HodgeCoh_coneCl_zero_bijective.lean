-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.coneCl_zero_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:10.241712+00:00
-- url     : https://prove2.me/submissions/6449d080-896e-4e1c-ad5b-7f22ec63ca30

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_63.hex_3a.Thm_GlobalTheory_HodgeCoh_HypF_toHyp_zero_bijective
import Theorems.hex_85.hex_7c.Thm_GlobalTheory_HodgeCoh_coneF_bijective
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
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
variable {T₀ : C} (hb : Function.Bijective (e T₀))
include hb
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (h : Limits.IsInitial T₀) : Function.Bijective (coneCl e he 0) :=
  (HypF.toHyp_zero_bijective F 0).comp (coneF_bijective e he hb h 0)
end GlobalTheory.HodgeCoh
