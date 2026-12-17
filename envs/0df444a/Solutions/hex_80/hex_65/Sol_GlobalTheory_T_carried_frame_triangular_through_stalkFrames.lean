-- Prove2me | solution 1 for GlobalTheory.T.carried_frame_triangular_through_stalkFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:01.387767+00:00
-- url     : https://prove2.me/submissions/74b77d3a-e08d-4d00-9b8b-31508ff4221d

import Mathlib
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFrames
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFramesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1f.hex_b0.Thm_GlobalTheory_ShFam_CarriesAt_tri_of_carries
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] (e : F ≃+* c.F) (C : FlagCpt Z e) (k : Type) [Field k] (φ : c.F →+* k) (x : Sp k ⟶ Z.X) (g : EigFrame Z φ x) (p : Sp k ⟶ C.Y.X), C.Carries p g → ∀ (y : C.Y.X) (ψ : C.Y.X.presheaf.stalk y →+* k) (φ₁ : c.F →+* C.Y.X.presheaf.stalk y) (f : EigFrame Z φ₁ (stalkPt C.Y y ≫ C.π ≫ genι Z)) (t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ), p = spMap ψ ≫ stalkPt C.Y y → f.Tri (algebraMap (C.Y.X.presheaf.stalk y) C.Y.X.functionField) C.f0 t → ∃ t' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → kˣ, f.Tri ψ g t' := by
  first | exact @GlobalTheory.ShFam.CarriesAt.tri_of_carries | exact GlobalTheory.ShFam.CarriesAt.tri_of_carries | (intros; apply GlobalTheory.ShFam.CarriesAt.tri_of_carries <;> assumption)
end _root_.GlobalTheory.T
