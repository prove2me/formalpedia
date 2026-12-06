-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Step.Maps.factors_powSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:50.575123+00:00
-- url     : https://prove2.me/submissions/aed6703f-6e16-495f-8bab-5eb79563478a

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
import Theorems.hex_39.hex_b2.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step GlobalTheory.CompanionTheory.GE.Step.Maps
attribute [local instance] algebraOfOver
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
  [X.Over (Spec (.of A))]
namespace GlobalTheory.CompanionTheory.GE.Step.Maps
theorem _root_.solution (P : X.Modules) (n : ℕ) {a : A} (ha : a ∈ I ^ 1) :
    (powSub I P (n + 1)).Factors ((powSub I P n).arrow ≫ GroundTheory.Arith.SchemeCoh.smulHom P (algebraMap A Γ(X, ⊤) a)) := by
  show (Subobject.mk (idealPowι I P (n + 1))).Factors _
  rw [Subobject.mk_factors_iff]
  refine ⟨(Subobject.underlyingIso (idealPowι I P n)).hom ≫ idealPowMul I P (n := n) a ha, ?_⟩
  show ((Subobject.underlyingIso (idealPowι I P n)).hom ≫ idealPowMul I P (n := n) a ha) ≫
    idealPowι I P (n + 1) = _
  rw [Category.assoc, idealPowMul_ι, ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  rfl
end GlobalTheory.CompanionTheory.GE.Step.Maps
