-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.continuous_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:55.610061+00:00
-- url     : https://prove2.me/submissions/f65785d4-4f44-4aba-8684-08f175719f97

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Theorems.hex_98.hex_19.Thm_GlobalTheory_HilbTensorRep_norm_tens
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) :
    Continuous tens := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hf : ∀ x, ‖tens x - tens x0‖ = Real.sqrt ((∏ i, ‖x i‖) ^ 2
      - 2 * RCLike.re (∏ i, ⟪x i, x0 i⟫_ℂ) + (∏ i, ‖x0 i‖) ^ 2) := by
    intro x
    rw [← norm_tens hi x, ← norm_tens hi x0, ← hi, ← norm_sub_sq (𝕜 := ℂ),
      Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous fun x : (∀ i, H i) => Real.sqrt ((∏ i, ‖x i‖) ^ 2
      - 2 * RCLike.re (∏ i, ⟪x i, x0 i⟫_ℂ) + (∏ i, ‖x0 i‖) ^ 2) := by
    refine Real.continuous_sqrt.comp (Continuous.add (Continuous.sub ?_ ?_) continuous_const)
    · exact (continuous_finsetProd _ fun i _ => (continuous_apply i).norm).pow 2
    · exact continuous_const.mul (RCLike.continuous_re.comp
        (continuous_finsetProd _ fun i _ => (continuous_apply i).inner continuous_const))
  have h := hc.tendsto x0
  rw [← hf x0, sub_self, norm_zero] at h
  exact h.congr fun x => (hf x).symm
end GlobalTheory.HilbTensorRep
