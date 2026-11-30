-- Prove2me | solution 1 for LeanPool.CencovPetz.MonotoneMetricFamily.eq_smul_fisher_of_isRational
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:36:57.70091+00:00
-- url     : https://prove2.me/submissions/11317caf-c026-495b-85fd-eebed8fc5acd

module
public import Definitions.hex_87.hex_37.Def_LeanPool_CencovPetz_RationalPoint
public import Definitions.hex_07.hex_1e.Def_LeanPool_CencovPetz_UniformScalarConstant
public import Definitions.hex_7a.hex_bd.Def_LeanPool_CencovPetz_PermutationInvariance
public import Definitions.hex_d9.hex_76.Def_LeanPool_CencovPetz_SplittingInvariance
public import Definitions.hex_75.hex_b4.Def_LeanPool_CencovPetz_UniformScalarMultiple
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_0c.hex_1b.Def_LeanPool_CencovPetz_CencovSplitPoint
public import Theorems.hex_53.hex_2a.Thm_LeanPool_CencovPetz_MonotoneMetricFamily_eq_smul_fisher_of_isSplitRepresentable
public import Theorems.hex_11.hex_1b.Thm_LeanPool_CencovPetz_MarkovMorphism_tangentPushforwardLinear_apply
public import Theorems.hex_55.hex_e7.Thm_LeanPool_CencovPetz_Simplex_IsRational_isSplitRepresentable
public import Theorems.hex_c8.hex_aa.Thm_LeanPool_CencovPetz_Simplex_uniform_apply
public import Theorems.hex_46.hex_f4.Thm_LeanPool_CencovPetz_TangentFin_Basis_dij_coe
public import Theorems.hex_8d.hex_cc.Thm_LeanPool_CencovPetz_TangentFin_Basis_dij_self
public import Theorems.hex_bf.hex_7d.Thm_LeanPool_CencovPetz_fisherBilin_apply
public import Theorems.hex_28.hex_6e.Thm_LeanPool_CencovPetz_tangentPushforward_apply
attribute [local simp] LeanPool.CencovPetz.MarkovMorphism.tangentPushforwardLinear_apply
attribute [local simp] LeanPool.CencovPetz.Simplex.uniform_apply
attribute [local simp] LeanPool.CencovPetz.TangentFin.Basis.dij_coe
attribute [local simp] LeanPool.CencovPetz.TangentFin.Basis.dij_self
attribute [local simp] LeanPool.CencovPetz.fisherBilin.apply
attribute [local simp] LeanPool.CencovPetz.tangentPushforward_apply



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
open LeanPool.CencovPetz.MonotoneMetricFamily
open MarkovMorphism
namespace LeanPool.CencovPetz.MonotoneMetricFamily
theorem _root_.solution (G : MonotoneMetricFamily)
    {α : Type} [Fintype α] [Nonempty α]
    (p : Simplex α) (hp : Simplex.IsRational (α := α) p)
    {a0 a1 : α} (ha01 : a0 ≠ a1) :
    ∀ u v : tangentSpace (α := α),
      G.g (α := α) p u v = (uniformScalar G 2 (by decide)) * fisherBilin p u v := by
  simpa using
    (eq_smul_fisher_of_isSplitRepresentable (G := G) (p := p) (hp := hp.isSplitRepresentable) ha01)
end LeanPool.CencovPetz.MonotoneMetricFamily
