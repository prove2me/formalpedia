-- Prove2me | solution 1 for P2M_ModelDimension_genMap_germ__fd166984c612
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:52:20.872124+00:00
-- url     : https://prove2.me/submissions/9c78ec81-3a0d-4354-9782-1a5d01db0f6e

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_1f.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenMapEqOfFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension
namespace ModelDimension
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (V : X.Opens)
    (hgV : genPt ξ ∈ V) (f : Γ(X, V)) (p : Cpt ξ) (hp : p.1 ∈ V) :
    genMap ξ p (X.presheaf.germ V p.1 hp f) =
      (X.presheaf.germ V (genPt ξ) hgV ≫ Scheme.stalkClosedPointTo ξ).hom f := by
  change (X.presheaf.germ V p.1 hp ≫ X.presheaf.stalkSpecializes p.2 ≫
      Scheme.stalkClosedPointTo ξ).hom f = _
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
end ModelDimension
