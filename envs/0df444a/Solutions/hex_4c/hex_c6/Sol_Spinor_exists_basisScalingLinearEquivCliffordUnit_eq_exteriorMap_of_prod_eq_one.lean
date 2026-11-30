-- Prove2me | solution 1 for Spinor.exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:26.544635+00:00
-- url     : https://prove2.me/submissions/09d737ef-0ef7-457e-bd0a-a250dffce54c

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_b3.hex_cc.Thm_Spinor_splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
import Theorems.hex_a7.hex_00.Thm_Spinor_exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_c1.hex_76.Thm_Spinor_basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hprod : (∏ j, t j) = 1) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map
          (((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) :
              W →ₗ[K] W))).toLinearMap := by
  classical
  let s : Finset ι := Finset.univ.erase i
  let L : List ι := s.toList
  let block : ι → W ≃ₗ[K] W := fun j =>
    if hji : j = i then
      1
    else
      basisScalingLinearEquiv (K := K) (W := W) b
        (Function.update (Function.update (fun _ => (1 : Kˣ)) j (t j)) i (t j)⁻¹)
  let xj : ι → (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ := fun j =>
    if hji : j = i then
      1
    else
      Classical.choose
        (exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
          (K := K) (V := V) (W := W) b (i := j) (j := i) hji (a := t j))
  have hxj :
      ∀ j,
        splitCliffordAction (K := K) W
            ((xj j : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
              CliffordAlgebra (QuadraticForm.dualProd K W)) =
          (ExteriorAlgebra.map ((block j : W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap := by
    intro j
    by_cases hji : j = i
    · subst hji
      ext x
      simp [xj, block, ExteriorAlgebra.map_id]
    · simpa [xj, block, hji] using
        (Classical.choose_spec
          (exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
            (K := K) (V := V) (W := W) b (i := j) (j := i) hji (a := t j))).2.2
  have hunitaryj :
      ∀ j,
        (((xj j : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [xj]
    · simpa [xj, hji] using
        (Classical.choose_spec
          (exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
            (K := K) (V := V) (W := W) b (i := j) (j := i) hji (a := t j))).1
  have hevenj :
      ∀ j,
        (((xj j : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [xj]
    · simpa [xj, hji] using
        (Classical.choose_spec
          (exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
            (K := K) (V := V) (W := W) b (i := j) (j := i) hji (a := t j))).2.1
  have hunitary :
      (((L.map xj).prod : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W)) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) := by
    induction L with
    | nil =>
        simp
    | cons j L ih =>
        simp only [List.map_cons, List.prod_cons, Units.val_mul]
        exact Submonoid.mul_mem _ (hunitaryj j) ih
  have heven :
      (((L.map xj).prod : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W)) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) := by
    induction L with
    | nil =>
        simp
    | cons j L ih =>
        simp only [List.map_cons, List.prod_cons, Units.val_mul]
        exact (CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem (hevenj j) ih
  have haction :
      splitCliffordAction (K := K) W
          ((((L.map xj).prod : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W))) =
        (ExteriorAlgebra.map
          ((((L.map block).prod : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by
    simpa using
      (splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
        (K := K) (V := V) (W := W) L xj block hxj)
  let ublock : ι → W ≃ₗ[K] W := fun j =>
    basisScalingLinearEquiv (K := K) (W := W) b
      (Function.update (Function.update (fun _ => (1 : Kˣ)) j (t j)) i (t j)⁻¹)
  have hpair :
      (s : Set ι).Pairwise fun j k => Commute (ublock j) (ublock k) := by
    exact basisScalingLinearEquiv_two_update_pairwise
      (K := K) (W := W) (b := b) (i := i) (t := t)
  have hpairBlock :
      (s : Set ι).Pairwise fun j k => Commute (block j) (block k) := by
    intro j hj k hk hjk
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simpa [block, ublock, hji, hki] using hpair hj hk hjk
  have hpairBlock_toFinset :
      (s.toList.toFinset : Set ι).Pairwise fun j k => Commute (block j) (block k) := by
    simpa [L] using hpairBlock
  have hLprod :
      (L.map block).prod = s.noncommProd block hpairBlock := by
    simpa [L, s, ublock] using
      (Finset.noncommProd_toFinset (l := s.toList) (f := block) hpairBlock_toFinset
        s.nodup_toList).symm
  have hsame :
      s.noncommProd block hpairBlock = s.noncommProd ublock hpair := by
    refine Finset.noncommProd_congr rfl ?_ hpairBlock
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [block, ublock, hji]
  have hscale :
      (L.map block).prod = basisScalingLinearEquiv (K := K) (W := W) b t := by
    rw [hLprod, hsame]
    exact (basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
      (K := K) (W := W) (b := b) (i := i) (t := t) hprod).symm
  refine ⟨(L.map xj).prod, hunitary, heven, ?_⟩
  simpa [hscale] using haction
end Spinor
