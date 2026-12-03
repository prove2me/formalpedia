-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.backOm_coneTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:01:34.298163+00:00
-- url     : https://prove2.me/submissions/edd28d52-064f-4a5b-813f-cb85c87b72c6

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_f2.hex_86.Thm_GlobalTheory_CechDR_SemiHom_mOm_id
import Theorems.hex_ae.hex_c3.Thm_GlobalTheory_CechDR_SemiHom_mOm_mOm
import Theorems.hex_98.hex_70.Thm_GlobalTheory_CechDR_SemiHom_of_algHom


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
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {q : ℕ} (ω : Om R B q) :
    backOm e hb q (coneTerm e q ω (ComposableArrows.mk₀ T₀)) = ω :=
  (SemiHom.mOm_mOm (SemiHom.of_algHom (e T₀)) _ (SemiHom.of_algHom (AlgHom.id R B))
    (fun b ↦ (AlgEquiv.ofBijective _ hb).symm_apply_apply b) ω).trans
    (SemiHom.mOm_id _ (fun _ ↦ rfl) ω)
end GlobalTheory.HodgeCoh
