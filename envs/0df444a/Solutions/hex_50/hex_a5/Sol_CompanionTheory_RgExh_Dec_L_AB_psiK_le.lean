-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.psiK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:54.275235+00:00
-- url     : https://prove2.me/submissions/7d8342fe-092c-4eb2-8952-cbacee76cd2d

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)) (Cf : ℝ)
    (hd : ∀ (g : S7.UJ ε) (k k' : S7.KG ε), ‖q (S7.toMK k * S7.toM g * S7.toMK k')‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2)
    (g : S7.UJ ε) :
    PsiK ε q w (S7.toM g) ≤ ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) := by
  unfold PsiK
  rw [← Finset.sum_mul, ← mul_assoc]
  gcongr
  refine iSup_le fun k => ?_
  have h := hd g 1 k
  have e1 : S7.toMK (1 : S7.KG ε) = 1 := rfl
  rw [e1, Matrix.one_mul] at h
  have hn : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hn]
  calc ENNReal.ofReal (‖q (S7.toM g * S7.toMK k)‖ ^ 2) ≤ ENNReal.ofReal (Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal Cf * ENNReal.ofReal (∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2) :=
        ENNReal.ofReal_mul' (Finset.sum_nonneg fun _ _ => by positivity)
    _ = ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp_rw [hn]
end CompanionTheory.RgExh.Dec.L.AB
