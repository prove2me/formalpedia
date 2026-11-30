-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.tmap_tmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:34.150928+00:00
-- url     : https://prove2.me/submissions/e05aced5-69a6-4f55-bdf8-71d55d2d68e0

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre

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
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} (jU : Spec A ⟶ S') {Z : Over S'}
  (jW : Spec B ⟶ Z.left) (φ : A ⟶ B)
variable {jU jW φ}
namespace GlobalTheory.FiniteKilled
theorem _root_.solution {R R' R'' : CommRingCat.{0}} {χ : A ⟶ R} {χ' : A ⟶ R'} {χ'' : A ⟶ R''}
    (σ : R ⟶ R') (h : χ ≫ σ = χ') (τ : R' ⟶ R'') (h' : χ' ≫ τ = χ'') :
    tmap jU τ h' ≫ tmap jU σ h = tmap jU (σ ≫ τ) (by rw [← Category.assoc, h, h']) := by
  ext1
  change Spec.map τ ≫ Spec.map σ = Spec.map (σ ≫ τ)
  rw [Spec.map_comp]
end GlobalTheory.FiniteKilled
