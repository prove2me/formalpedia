-- Prove2me | solution 1 for GlobalTheory.IdemCompare.sum_dual_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:11.289862+00:00
-- url     : https://prove2.me/submissions/2884da5b-cd5f-4e59-9c6d-ddd240bd4766

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι ℚ E) (c : Basis κ ℚ E) (τ : E →+* C) :
    ∑ i, b.traceDual i ⊗ₜ[ℚ] τ (b i) = ∑ j, c j ⊗ₜ[ℚ] τ (c.traceDual j) := by
  have h1 : ∀ i, b.traceDual i = ∑ j, Algebra.trace ℚ E (b.traceDual i * c.traceDual j) • c j := by
    intro i
    conv_lhs => rw [← c.traceDual.traceDual.sum_repr (b.traceDual i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, Basis.traceDual_traceDual]
  have h2 : ∀ j, c.traceDual j = ∑ i, Algebra.trace ℚ E (b.traceDual i * c.traceDual j) • b i := by
    intro j
    conv_lhs => rw [← b.traceDual.traceDual.sum_repr (c.traceDual j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, Basis.traceDual_traceDual, mul_comm]
  calc ∑ i, b.traceDual i ⊗ₜ[ℚ] τ (b i)
      = ∑ i, ∑ j, Algebra.trace ℚ E (b.traceDual i * c.traceDual j) • (c j ⊗ₜ[ℚ] τ (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [h1 i, TensorProduct.sum_tmul]
        simp only [TensorProduct.smul_tmul']
    _ = ∑ j, c j ⊗ₜ[ℚ] τ (c.traceDual j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [h2 j, map_sum, TensorProduct.tmul_sum]
        simp only [map_rat_smul, TensorProduct.tmul_smul]
end GlobalTheory.IdemCompare
