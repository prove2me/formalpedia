-- Prove2me | solution 1 for SoberonConvexBody.Tensors.zero_can_be_reframed_to_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:35.972795+00:00
-- url     : https://prove2.me/submissions/e9cb8230-7219-4654-aa46-95e48c639648

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_7d.hex_ed.Thm_SoberonConvexBody_Tensors_zero_columns_are_coordinates
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    ∃ p : Equiv.Perm (Fin 4), ∃ s : Fin 4 -> Real,
      (forall i, (s i)^2 = 1) ∧ reframe p s q = standardFrame := by
  classical
  choose k hk hs using zero_columns_are_coordinates q hq hz
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    have hInner : inner Real (q i) (q j) = 0 := by simpa [hne] using hq i j
    have hmult : q i (k i) * q j (k j) = 0 := by
      have hv : inner Real (q i) (q j) = q i (k i) * q j (k j) := by
        conv_lhs => rw [hk i, hk j]
        rw [real_inner_smul_left, real_inner_smul_right, inner_coordinateVector_left]
        simp [hij]
      rw [hv] at hInner
      exact hInner
    rcases mul_eq_zero.mp hmult with hi | hj
    · have := hs i
      rw [hi] at this
      norm_num at this
    · have := hs j
      rw [hj] at this
      norm_num at this
  have hbij : Function.Bijective k :=
    (Fintype.bijective_iff_injective_and_card k).mpr ⟨hinj, rfl⟩
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective k hbij
  let p := e.symm
  let s : Fin 4 -> Real := fun i => q (p i) i
  have hkp : forall i, k (p i) = i := by
    intro i
    exact e.apply_symm_apply i
  have hs' : forall i, (s i)^2 = 1 := by
    intro i
    have h := hs (p i)
    simpa [hkp, s] using h
  refine ⟨p, s, hs', ?_⟩
  funext i
  have hcol : q (p i) = s i • coordinateVector i := by
    simpa [hkp, s] using hk (p i)
  change s i • q (p i) = coordinateVector i
  rw [hcol, smul_smul, ← pow_two, hs' i, one_smul]
end SoberonConvexBody.Tensors
