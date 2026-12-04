-- Prove2me | solution 1 for GlobalTheory.HeckeKeep.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:25:39.776512+00:00
-- url     : https://prove2.me/submissions/c8950d9c-8e4e-4c54-8b18-bf995df3244f

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_d1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemMult
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_SphericalOps_exists_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeKeep
variable {D : D7} {V : HSp D}
theorem solution (V : HSp D) (f : Formalism.L2.Theta.AE D) : ∃ L : Subgroup (GA D V), ∀ g, g ∈ L ↔ SuppF V f g := by
  refine ⟨{ carrier := {g | SuppF V f g}
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, fun g => Iff.rfl⟩
  · intro a b ha hb
    change SuppF V f a at ha
    change SuppF V f b at hb
    change SuppF V f (a * b)
    intro i j
    have hm : Formalism.L2.Theta.mt V (a * b) = Formalism.L2.Theta.mt V a * Formalism.L2.Theta.mt V b := by
      unfold Formalism.L2.Theta.mt
      rw [map_mul, Units.val_mul]
    have e : Formalism.L2.Theta.mt V a * Formalism.L2.Theta.mt V b - 1 =
        (Formalism.L2.Theta.mt V a - 1) * Formalism.L2.Theta.mt V b + (Formalism.L2.Theta.mt V b - 1) := by
      rw [sub_mul, one_mul]; abel
    rw [hm, e, Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, ha i k]
    · exact hb i j
  · change SuppF V f 1
    intro i j
    have h : Formalism.L2.Theta.mt V 1 = 1 := by
      unfold Formalism.L2.Theta.mt
      rw [map_one, Units.val_one]
    rw [h, sub_self]
    simp
  · intro a ha
    change SuppF V f a at ha
    change SuppF V f a⁻¹
    have hinv : Formalism.L2.Theta.mt V a⁻¹ * Formalism.L2.Theta.mt V a = 1 := by
      unfold Formalism.L2.Theta.mt
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have e : Formalism.L2.Theta.mt V a⁻¹ - 1 =
        -(Formalism.L2.Theta.mt V a⁻¹ * (Formalism.L2.Theta.mt V a - 1)) := by
      rw [mul_sub, hinv, mul_one]; abel
    intro i j
    rw [e, Matrix.neg_apply, Matrix.mul_apply, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm, ha k j]
