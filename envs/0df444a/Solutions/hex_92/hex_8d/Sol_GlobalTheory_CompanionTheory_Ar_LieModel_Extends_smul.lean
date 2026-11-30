-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.Extends.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:30.712483+00:00
-- url     : https://prove2.me/submissions/1e5ff1e6-2f7d-43a9-a5a3-affc8227e39f

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_7e.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_scale
import Theorems.hex_23.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_base_scale
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieModel
variable (M : LieModel G ξ E)
variable {M}
namespace GlobalTheory.CompanionTheory.Ar.LieModel
namespace Extends
theorem _root_.solution {p : Cpt ξ} {e : E}
    {v : epsAt (R := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) ⟶ G}
    (h : M.Extends p e v) (s : X.presheaf.stalk p.1) :
    M.Extends p (genMap ξ p s • e) (epsScale (R := X.presheaf.stalk p.1) _ s ≫ v) := by
  rw [extends_iff] at *
  exact ⟨isTanAt_scale s h.1, by rw [M.pt_smul, h.2, ← Category.assoc, ← base_scale, Category.assoc]⟩
end Extends
end GlobalTheory.CompanionTheory.Ar.LieModel
