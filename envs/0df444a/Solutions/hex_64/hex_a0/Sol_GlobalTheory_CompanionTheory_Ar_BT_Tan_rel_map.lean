-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.rel_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:32:19.320239+00:00
-- url     : https://prove2.me/submissions/d2db05c0-16ba-4d5b-a7c8-b94fbf249dbc

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_cc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversalStatement
import Definitions.hex_d8.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomAddMulOfUnitSectionStatement
import Definitions.hex_66.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEvalStatement
import Definitions.hex_be.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RelOfTorsion
import Theorems.hex_c7.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_derRing_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieEx
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
  {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}
  {j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤))}
  {V V' : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
  [AddCommGroup V'] [Module R V'] [Module Rᵐᵒᵖ V'] [IsCentralScalar R V']
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan
theorem _root_.solution {ψ : omega (Γ.btOrder ⊤) →ₗ[R] V} {v : ob x V ⟶ G} (h : TanRel Γ i j ψ v) (π : V →ₗ[R] V') :
    TanRel Γ i j (π ∘ₗ ψ) (hom x π ≫ v) := by
  obtain ⟨y, a, b, c⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map π).toRingHom) ≫ y, ?_, ?_, ?_⟩
  · rw [Category.assoc, a, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (TrivSqZeroExt.map π).commutes r
  · rw [Category.assoc, b, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro f
    exact derRing_comp (ev1 Γ) ψ π f
  · rw [Category.assoc, c]
    rfl
end GlobalTheory.CompanionTheory.Ar.BT.Tan
