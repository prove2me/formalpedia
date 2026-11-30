-- Prove2me | solution 1 for GlobalTheory.Et.Small.good_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:40.785886+00:00
-- url     : https://prove2.me/submissions/adbb33af-55a1-4371-b1ac-3bc5d7fdaa61

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_e6.hex_1c.Thm_GlobalTheory_Et_Small_lan_preservesFiniteLimits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
namespace GlobalTheory.Et.Small
theorem _root_.solution {C : Type 1} [Category.{0} C] {D : Type 1} [Category.{0} D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K] [G.IsCocontinuous J K]
    (h : ∀ X : Dᵒᵖ, HasExactColimitsOfShape (CostructuredArrow G.op X) Ab.{1}) :
    Good (G.sheafPushforwardContinuous Ab.{1} J K) := by
  have := lan_preservesFiniteLimits Ab.{1} G.op h
  have adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G Ab.{1} J K
  have := adj.isRightAdjoint
  have := (G.sheafAdjunctionCocontinuous Ab.{1} J K).isLeftAdjoint
  have : (Functor.sheafPullbackConstruction.sheafPullback G Ab.{1} J K).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact ⟨inferInstance, inferInstance,
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj⟩
end GlobalTheory.Et.Small
