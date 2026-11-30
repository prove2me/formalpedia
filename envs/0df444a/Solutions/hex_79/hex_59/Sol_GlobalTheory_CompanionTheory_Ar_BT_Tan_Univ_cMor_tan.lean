-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.cMor_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:46.04304+00:00
-- url     : https://prove2.me/submissions/d419a693-e792-431c-ace1-a807849d1024

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_fst_comp_iota
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff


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
theorem _root_.solution {v : ob x V ⟶ G} (hv : zsec x ≫ v = 1) : IsTanAt G (xB x V) (cMor x V ≫ v) := by
  rw [isTanAt_iff]
  have h : zsec (xB x V) ≫ cMor x V = (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R V)))) rfl : Over.mk (xB x V) ⟶ Over.mk x) ≫ zsec x := by
    ext1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    exact fst_comp_iota
  rw [← Category.assoc, h, Category.assoc, hv, MonObj.comp_one]
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
