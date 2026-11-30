-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.cMor_hom_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:24:51.915484+00:00
-- url     : https://prove2.me/submissions/2b252f79-3573-48e0-b7b1-6b09718ba492

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_07.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_comp_prod
import Theorems.hex_8f.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_pt_sum
import Theorems.hex_b5.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_hom_univ
import Theorems.hex_03.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_cMor_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
variable {L' : Type} [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L']
  [IsScalarTower R (TrivSqZeroExt R V) L'] {β : L →ₗ[R] L'}
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution (M : LieModel G x L) (M' : LieModel G (xB x V) L')
    (hj : ∀ y, (M'.pt (β y)).left =
      Spec.map (CommRingCat.ofHom (dualMap (algebraMap R (TrivSqZeroExt R V)))) ≫ (M.pt y).left)
    (e : J → L) (w : J → Module.Dual R L) (φ : Module.Dual R L →ₗ[R] V) :
    cMor x V ≫ hom x φ ≫ univ M e w =
      M'.pt (∑ k, (TrivSqZeroExt.inr (φ (w k)) : TrivSqZeroExt R V) • β (e k)) := by
  rw [hom_univ, comp_prod, pt_sum]
  exact Finset.prod_congr rfl fun k _ => cMor_pt M M' hj _ _
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
