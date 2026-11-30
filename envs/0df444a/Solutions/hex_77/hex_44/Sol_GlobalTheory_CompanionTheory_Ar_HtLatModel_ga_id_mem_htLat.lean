-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_id_mem_htLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:59:01.195134+00:00
-- url     : https://prove2.me/submissions/aa317a08-1350-4a3d-b2f6-68c942ea2d4b

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Theorems.hex_b5.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_isHTFormOver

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution (p : Cpt ξ) [IsDomain (X.presheaf.stalk p.1)] (N : ℕ)
    (hN : IsUnit (N : X.presheaf.stalk p.1)) :
    (LinearMap.id : Module.Dual Ω Ω) ∈ (LieInh.gaLie ξ).htLat N p := by
  refine Submodule.subset_span (ga_isHTFormOver (R := X.presheaf.stalk p.1) _ _ ?_ N hN)
  change Spec.map (X.presheaf.stalkSpecializes p.2 ≫ Scheme.stalkClosedPointTo ξ) ≫ _ = _
  rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
end GlobalTheory.CompanionTheory.Ar.HtLatModel
