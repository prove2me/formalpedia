-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.spec_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:48.723779+00:00
-- url     : https://prove2.me/submissions/268b812a-a91f-4a28-8556-59bb5865720d

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
import Theorems.hex_4b.hex_ee.Thm_GlobalTheory_FiniteKilled_spec_inv_appTop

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
theorem _root_.solution {X : Scheme.{0}} {B : CommRingCat.{0}} (k : X ⟶ Spec B) (α β : B ⟶ B) (b0 : B)
    (hu : IsUnit (((Scheme.ΓSpecIso B).inv ≫ k.appTop).hom b0))
    (h : ∀ b, b0 * (α.hom b - β.hom b) = 0) : k ≫ Spec.map α = k ≫ Spec.map β := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← cancel_epi (Scheme.ΓSpecIso B).inv,
    ← Category.assoc, ← Category.assoc, spec_inv_appTop, spec_inv_appTop, Category.assoc, Category.assoc]
  ext b
  have e := congrArg ((Scheme.ΓSpecIso B).inv ≫ k.appTop).hom (h b)
  rw [map_mul, map_sub, map_zero, hu.mul_right_eq_zero, sub_eq_zero] at e
  exact e
end GlobalTheory.FiniteKilled
