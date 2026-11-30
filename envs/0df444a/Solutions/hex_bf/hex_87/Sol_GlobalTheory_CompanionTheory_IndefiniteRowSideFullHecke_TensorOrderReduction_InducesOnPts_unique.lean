-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction.InducesOnPts.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:06:18.312289+00:00
-- url     : https://prove2.me/submissions/73263d1b-e268-4d28-94ae-b083c9f70b6e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
namespace InducesOnPts
theorem _root_.solution {Γ : QFGroup R T} {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left} (hi : Γ.IsTorsionAlong G x N i)
    {a : G ⟶ G} {b c : T →* T} (hb : InducesOnPts Γ i a b) (hc : InducesOnPts Γ i a c) : b = c := by
  ext t
  have h := hi.inj _ (Γ.pt (b t)) (Γ.pt (c t)) ((hb t).trans (hc t).symm)
  let p : Spec (CommRingCat.of (FractionRing R)) := (⊥ : PrimeSpectrum (FractionRing R))
  exact Γ.pt_inj _ _ p p (by rw [h])
end InducesOnPts
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
