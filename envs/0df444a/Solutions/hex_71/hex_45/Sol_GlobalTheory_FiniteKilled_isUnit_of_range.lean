-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.isUnit_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:51:27.0948+00:00
-- url     : https://prove2.me/submissions/178ef632-9c39-4af5-9207-98f43481cb31

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
import Theorems.hex_fa.hex_b3.Thm_P2M_GlobalTheory_FiniteKilled_isUnit_of_basicOpen_eq_top__258cecb41d4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FiniteKilled
namespace GlobalTheory.FiniteKilled
theorem _root_.solution {X S : Scheme.{0}} {U : S.Opens} (hU : IsAffineOpen U) {B : CommRingCat.{0}}
    (k : X ⟶ Spec B) (φ : Γ(S, U) ⟶ B) (g : Γ(S, U))
    (hr : ∀ x, (k ≫ Spec.map φ ≫ hU.fromSpec).base x ∈ S.basicOpen g) :
    IsUnit (((Scheme.ΓSpecIso B).inv ≫ k.appTop).hom (φ.hom g)) := by
  have e1 : ((Scheme.ΓSpecIso B).inv ≫ k.appTop).hom (φ.hom g) =
      (k ≫ Spec.map φ).appTop.hom ((Scheme.ΓSpecIso Γ(S, U)).inv.hom g) := by
    have := Scheme.ΓSpecIso_naturality φ
    rw [← Iso.eq_comp_inv] at this
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.comp_apply]
    rw [this]
    simp only [CommRingCat.comp_apply]
    congr 2
    exact congrArg φ.hom (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(S, U)) g).symm
  rw [e1]
  apply isUnit_of_basicOpen_eq_top'
  have e2 := Scheme.preimage_basicOpen (k ≫ Spec.map φ) ((Scheme.ΓSpecIso Γ(S, U)).inv.hom g)
  have e3 := Scheme.preimage_basicOpen hU.fromSpec g
  rw [IsAffineOpen.fromSpec_app_self, CommRingCat.comp_apply, Scheme.basicOpen_res_eq] at e3
  change X.basicOpen ((k ≫ Spec.map φ).app ⊤ _) = ⊤
  rw [← e2, ← e3, eq_top_iff]
  intro x _
  exact hr x
end GlobalTheory.FiniteKilled
