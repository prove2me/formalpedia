-- Prove2me | solution 1 for OrderClosures.solovay_union_cylinders_below
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:06:34.635518+00:00
-- url     : https://prove2.me/submissions/144c20e4-4dc3-4f26-8cdb-b78691e405d2

module
public import Definitions.hex_63.hex_09.Def_LeanPool_OrderClosures_OrderAdherence
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Category.Stonean.Basic
public import Mathlib.Order.PrimeSeparator
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Definitions.hex_32.hex_9a.Def_LeanPool_OrderClosures_Solovay
public import Theorems.hex_de.hex_61.Thm_LLexpr_NormalForm_eval_add
public import Theorems.hex_ce.hex_97.Thm_LLexpr_NormalForm_eval_inf
public import Theorems.hex_78.hex_70.Thm_LLexpr_NormalForm_eval_negate
public import Theorems.hex_b1.hex_bb.Thm_LLexpr_NormalForm_eval_smul
public import Theorems.hex_0b.hex_e2.Thm_LLexpr_NormalForm_eval_sup
public import Theorems.hex_38.hex_72.Thm_LLexpr_NormalForm_eval_var
public import Theorems.hex_09.hex_62.Thm_LLexpr_NormalForm_eval_zero
public import Theorems.hex_cd.hex_ec.Thm_LLexpr_SupLinearCombination_eval_add
public import Theorems.hex_c3.hex_17.Thm_LLexpr_SupLinearCombination_eval_singleton
public import Theorems.hex_e5.hex_16.Thm_LLexpr_SupLinearCombination_eval_smul
public import Theorems.hex_fe.hex_3d.Thm_LLexpr_SupLinearCombination_eval_sup
public import Theorems.hex_79.hex_13.Thm_LLexpr_eval_add
public import Theorems.hex_92.hex_3d.Thm_LLexpr_eval_inf
public import Theorems.hex_fa.hex_7c.Thm_LLexpr_eval_reindexExpr
public import Theorems.hex_64.hex_40.Thm_LLexpr_eval_smul
public import Theorems.hex_55.hex_07.Thm_LLexpr_eval_sup
public import Theorems.hex_91.hex_66.Thm_LLexpr_eval_var
public import Theorems.hex_37.hex_d7.Thm_LLexpr_eval_zero
public import Theorems.hex_5f.hex_0f.Thm_LLexpr_normalize_eval
public import Theorems.hex_99.hex_c2.Thm_Positive_extension_apply
public import Theorems.hex_50.hex_88.Thm_VectorSublattice_coe_toSubmodule
public import Theorems.hex_3e.hex_e8.Thm_VectorSublattice_mem_bot
public import Theorems.hex_27.hex_28.Thm_VectorSublattice_mem_top
public import Theorems.hex_4e.hex_fd.Thm_coe_toCompletionVecLatHom
attribute [local simp] LLexpr.NormalForm.eval_add
attribute [local simp] LLexpr.NormalForm.eval_inf
attribute [local simp] LLexpr.NormalForm.eval_negate
attribute [local simp] LLexpr.NormalForm.eval_smul
attribute [local simp] LLexpr.NormalForm.eval_sup
attribute [local simp] LLexpr.NormalForm.eval_var
attribute [local simp] LLexpr.NormalForm.eval_zero
attribute [local simp] LLexpr.SupLinearCombination.eval_add
attribute [local simp] LLexpr.SupLinearCombination.eval_singleton
attribute [local simp] LLexpr.SupLinearCombination.eval_smul
attribute [local simp] LLexpr.SupLinearCombination.eval_sup
attribute [local simp] LLexpr.eval_add
attribute [local simp] LLexpr.eval_inf
attribute [local simp] LLexpr.eval_reindexExpr
attribute [local simp] LLexpr.eval_smul
attribute [local simp] LLexpr.eval_sup
attribute [local simp] LLexpr.eval_var
attribute [local simp] LLexpr.eval_zero
attribute [local simp] LLexpr.normalize_eval
attribute [local simp] Positive.extension_apply
attribute [local simp] VectorSublattice.coe_toSubmodule
attribute [local simp] VectorSublattice.mem_bot
attribute [local simp] VectorSublattice.mem_top
attribute [local simp] coe_toCompletionVecLatHom



set_option autoImplicit true
@[expose] public section
public section
open Set
noncomputable section
open OrderClosures
universe u
variable (Gamma : Type u) [LinearOrder Gamma] [TopologicalSpace Gamma]
  [DiscreteTopology Gamma]
omit [LinearOrder Gamma]
namespace OrderClosures
theorem _root_.solution
    (U : RegularOpen (SolovayProduct Gamma)) :
    (((U : TopologicalSpace.Opens (SolovayProduct Gamma)) :
        Set (SolovayProduct Gamma))) =
      ⋃ V ∈ solovayCylindersBelow Gamma U,
        ((((V : RegularOpen (SolovayProduct Gamma)) :
          TopologicalSpace.Opens (SolovayProduct Gamma)) :
            Set (SolovayProduct Gamma))) := by
  ext x
  constructor
  · intro hxU
    rcases isOpen_pi_iff.mp
        (U : TopologicalSpace.Opens (SolovayProduct Gamma)).2 x hxU with
      ⟨F, v, hv, hvU⟩
    let V := solovayCylinder Gamma F x
    have hVU :
        ((((V : RegularOpen (SolovayProduct Gamma)) :
          TopologicalSpace.Opens (SolovayProduct Gamma)) :
            Set (SolovayProduct Gamma))) ⊆
          (((U : TopologicalSpace.Opens (SolovayProduct Gamma)) :
            Set (SolovayProduct Gamma))) := by
      intro y hy
      apply hvU
      intro i hi
      have hyi : y i = x i := by
        apply (mem_solovayCylinderSet Gamma F x y).mp
          (show y ∈ solovayCylinderSet Gamma F x by exact hy)
        exact Finset.mem_coe.mp hi
      rw [hyi]
      exact (hv i (Finset.mem_coe.mp hi)).2
    have hVS : V ∈ solovayCylindersBelow Gamma U :=
      ⟨F, x, rfl, hVU⟩
    simp only [Set.mem_iUnion]
    refine ⟨V, hVS, ?_⟩
    exact (mem_solovayCylinderSet Gamma F x x).mpr fun _ _ ↦ rfl
  · simp only [Set.mem_iUnion]
    rintro ⟨V, ⟨F, g, rfl, hVU⟩, hxV⟩
    exact hVU hxV
end OrderClosures
