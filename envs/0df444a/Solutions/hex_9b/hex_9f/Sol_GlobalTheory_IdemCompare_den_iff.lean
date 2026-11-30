-- Prove2me | solution 1 for GlobalTheory.IdemCompare.den_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:18.316635+00:00
-- url     : https://prove2.me/submissions/eaf8f6bb-fc21-40e6-83a7-3df427fa405a

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_IdemCompare_mul_idem_mem_iff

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
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) (δ : E) :
    (∀ i, IsIntegral ℤ (δ * dualBasis b i)) ↔
      ∀ R : Subring C, (∀ a : 𝓞 E, τ (a : E) ∈ R) →
        ((1 : E) ⊗ₜ[ℚ] τ δ) * idem b τ ∈ integralPart E R := by
  simp only [mul_idem_mem_iff, ← map_mul]
  constructor
  · intro h R hR i
    exact hR ⟨_, h i⟩
  · intro h i
    obtain ⟨a, ha⟩ := h (τ.comp (algebraMap (𝓞 E) E)).range (fun a => ⟨a, rfl⟩) i
    have : (a : E) = δ * dualBasis b i := τ.injective ha
    rw [← this]; exact a.isIntegral_coe
end GlobalTheory.IdemCompare
