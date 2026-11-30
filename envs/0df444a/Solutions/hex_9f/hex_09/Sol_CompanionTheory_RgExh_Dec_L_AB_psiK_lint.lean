-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.psiK_lint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:12.835017+00:00
-- url     : https://prove2.me/submissions/1b357c66-2648-4885-ba6e-0bb28f483d5a

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Theorems.hex_5e.hex_93.Thm_CompanionTheory_RgExh_Dec_L_AB_continuous_hs
import Theorems.hex_50.hex_a5.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_le
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e6.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_continuous_hs
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM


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
    (hT : ∀ h ∈ T, LevelF ε h w) (hTc : ∀ h ∈ T, Continuous fun g : S7.UJ ε => h (S7.toM g)) :
    ∫⁻ g : S7.UJ ε, PsiK ε q w (S7.toM g) ∂Measure.haar < ⊤ := by
  calc ∫⁻ g : S7.UJ ε, PsiK ε q w (S7.toM g) ∂Measure.haar
      ≤ ∫⁻ g : S7.UJ ε, ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) ∂Measure.haar :=
        lintegral_mono fun g => psiK_le q w T Cf hd g
    _ = ENNReal.ofReal Cf * ∑ h ∈ T, ∫⁻ g : S7.UJ ε, ‖h (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) ∂Measure.haar := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
        intro h hh
        exact (((ENNReal.continuous_pow 2).comp (hTc h hh).enorm).measurable.mul
          (ENNReal.measurable_ofReal.comp ((continuous_hs.comp (S7.continuous_toM ε)).measurable.pow_const w))).aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun h hh => hT h hh)
end CompanionTheory.RgExh.Dec.L.AB
