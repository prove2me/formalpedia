-- Prove2me | solution 1 for GlobalTheory.blockFieldPairProjections.pair_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:39.747709+00:00
-- url     : https://prove2.me/submissions/d19c4e43-0615-4739-a979-24ce75247584

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
import Theorems.hex_2e.hex_95.Thm_GlobalTheory_blockFieldPairProjections_single_mul
import Theorems.hex_8a.hex_fa.Thm_GlobalTheory_blockFieldPairProjections_one_tmul_single_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.blockFieldPairProjections
theorem _root_.solution (s : SplitPlace L) (δ : 𝓞 L) {N : ℕ} (hN : 0 < N) {a b : s.v.adicCompletion L⁺}
    (h1 : (a + b) / 2 / N ∈ s.v.adicCompletionIntegers L⁺)
    (h2 : (a - b) / (2 * s.i δ) / N ∈ s.v.adicCompletionIntegers L⁺) :
    ∃ y ∈ ALint L, pair s δ a b = (N : AL L) * y := by
  haveI : CharZero (s.v.adicCompletion L⁺) := charZero_of_injective_algebraMap (algebraMap L⁺ _).injective
  have hN' : (N : s.v.adicCompletion L⁺) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hδ : (δ : L) ⊗ₜ[L⁺] (1 : AFplus L) ∈ ALint L := Subring.subset_closure (Or.inl ⟨δ, rfl⟩)
  refine ⟨_, add_mem (one_tmul_single_mem h1) (mul_mem hδ (one_tmul_single_mem h2)), ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← nsmul_eq_mul, smul_add, ← tmul_smul, ← tmul_smul,
    ← single_mul, ← single_mul, mul_div_cancel₀ _ hN', mul_div_cancel₀ _ hN', pair]
end GlobalTheory.blockFieldPairProjections
