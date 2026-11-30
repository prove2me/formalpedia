-- Prove2me | solution 1 for GlobalTheory.IdemCompare.mul_idem_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:28.135825+00:00
-- url     : https://prove2.me/submissions/5d7616a8-8ce6-47aa-8977-743fabe0cb3d

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_03.hex_1b.Thm_GlobalTheory_IdemCompare_sum_mem_integralPart_iff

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
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C)
    (R : Subring C) (c : C) :
    ((1 : E) ⊗ₜ[ℚ] c) * idem b τ ∈ integralPart E R ↔ ∀ i, c * τ (dualBasis b i) ∈ R := by
  rw [← sum_mem_integralPart_iff b R]
  simp [idem, Finset.mul_sum]
end GlobalTheory.IdemCompare
