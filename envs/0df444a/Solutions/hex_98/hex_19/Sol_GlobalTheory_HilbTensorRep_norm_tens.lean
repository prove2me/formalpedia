-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.norm_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:51.371613+00:00
-- url     : https://prove2.me/submissions/1aa3c38b-f8f8-43fe-8481-ed226eb8e83c

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar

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
theorem _root_.solution (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) (x : ∀ i, H i) :
    ‖tens x‖ = ∏ i, ‖x i‖ := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tens x)
  rw [hi, Finset.prod_congr rfl (fun i _ => inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x i)),
    Finset.prod_pow] at h1
  have h2 : ‖tens x‖ ^ 2 = (∏ i, ‖x i‖) ^ 2 := by
    exact_mod_cast h1.symm
  exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    two_ne_zero).mp h2
end GlobalTheory.HilbTensorRep
