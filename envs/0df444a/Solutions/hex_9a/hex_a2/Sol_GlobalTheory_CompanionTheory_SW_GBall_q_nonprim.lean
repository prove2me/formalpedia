-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GBall.q_nonprim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:22:28.086423+00:00
-- url     : https://prove2.me/submissions/841c9e0a-ac90-4bb1-ac63-443ddb08167d

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Theorems.hex_03.hex_1c.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_int
import Theorems.hex_99.hex_57.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_smul
import Theorems.hex_92.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_ne_zero
import Theorems.hex_27.hex_0a.Thm_GlobalTheory_CompanionTheory_SW_GBall_div_int
import Theorems.hex_69.hex_06.Thm_GlobalTheory_CompanionTheory_SW_GBall_val_pp
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_LocalDensityCompare_q_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.SW.GBall
theorem _root_.solution (h2 : Valued.v (2 : Fv F v) = 1) {B : Matrix ι ι (Fv F v)}
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) {π : Fv F v}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) {x : ι → Fv F v}
    (hx : ∀ i, x i ∈ v.adicCompletionIntegers F) (hnp : ¬ ∃ i, Valued.v (x i) = 1) :
    Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x))) ≤ WithZero.exp (-2 : ℤ) := by
  have hlt : ∀ i, Valued.v (x i) ≠ 1 := fun i h => hnp ⟨i, h⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ι → Fv F v, (∀ i, y i ∈ v.adicCompletionIntegers F) ∧
      x = fun i => π * y i :=
    ⟨fun i => π⁻¹ * x i, fun i => div_int hπ (hx i) (hlt i), by
      funext i; rw [← mul_assoc, mul_inv_cancel₀ (pi_ne_zero hπ), one_mul]⟩
  rw [q_smul, val_pp hπ]
  calc WithZero.exp (-2 : ℤ) * Valued.v ((2 : Fv F v)⁻¹ * (y ⬝ᵥ (B *ᵥ y)))
      ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left (q_int h2 hB hy) zero_le
    _ = WithZero.exp (-2 : ℤ) := mul_one _
end GlobalTheory.CompanionTheory.SW.GBall
