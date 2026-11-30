-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:47:34.793291+00:00
-- url     : https://prove2.me/submissions/a8a3738a-1553-4354-8c83-f47d8a558aa7

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Theorems.hex_3f.hex_8f.Thm_CompanionTheory_RgExh_Dec_L_AB_far_est
import Theorems.hex_2b.hex_13.Thm_CompanionTheory_RgExh_Dec_L_AB_ball_est
import Theorems.hex_5e.hex_93.Thm_CompanionTheory_RgExh_Dec_L_AB_continuous_hs
import Theorems.hex_cb.hex_92.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_ge
import Theorems.hex_6f.hex_e2.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_meas
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e6.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_continuous_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (hLC : LineChain) (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (hn : 0 < n) (s : ℝ) (hs : s ≤ 0) (hL : ∀ f ∈ S, LevelF ε f s)
    (c'' : ℝ) (hc0 : 0 < c'') (hc1 : c'' ≤ 1) (hz : ∀ j, ∀ z ∈ Z j, z.re ≠ -(r j + s + c''))
    (w : ℝ) (hw1 : s ≤ w) (hw2 : w ≤ s + 2 * c₁ * c'') : ∀ f ∈ S, LevelF ε f w := by
  obtain ⟨U, hUm, hUK, hUcov, hUτ⟩ := H.cover
  set R₂ : ℝ := max (max R₀ 1) (Real.exp (1 / c₁)) with hR₂def
  have hR₂1 : 1 ≤ R₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₂0 : R₀ ≤ R₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₂' : 1 ≤ c₁ * Real.log R₂ := by
    have h1 : 1 / c₁ ≤ Real.log R₂ := by
      rw [← Real.log_exp (1 / c₁)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hc := H.c1pos
    calc (1:ℝ) = c₁ * (1 / c₁) := by field_simp
      _ ≤ c₁ * Real.log R₂ := by gcongr
  intro f hf
  have hcont := H.cont f hf
  have hmhs : Measurable fun g : S7.UJ ε => Formalism.REAL.hs (S7.toM g) :=
    (continuous_hs.comp (S7.continuous_toM ε)).measurable
  set ball : S7.UJ ε → ℝ≥0∞ := {g | Formalism.REAL.hs (S7.toM g) ≤ R₂}.indicator
      (fun g => ‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w)) with hball
  set far : Fin m → S7.UJ ε → ℝ≥0∞ := fun j => (U j ∩ {g | R₂ < Formalism.REAL.hs (S7.toM g)}).indicator
      (fun g => PsiK ε f w (S7.toM g)) with hfar
  have hmball : Measurable ball := by
    refine Measurable.indicator ?_ (measurableSet_le hmhs measurable_const)
    exact (hcont.enorm.measurable.pow_const 2).mul ((hmhs.pow_const w).ennreal_ofReal)
  have hmfar : ∀ j ∈ (Finset.univ : Finset (Fin m)), Measurable (far j) := fun j _ =>
    (psiK_meas f w hcont).indicator ((hUm j).inter (measurableSet_lt measurable_const hmhs))
  have hpt : ∀ g, ‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) ≤ ball g + ∑ j, far j g := by
    intro g
    by_cases hg : Formalism.REAL.hs (S7.toM g) ≤ R₂
    · have e : ball g = ‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) :=
        Set.indicator_of_mem (show g ∈ {g | Formalism.REAL.hs (S7.toM g) ≤ R₂} from hg) _
      rw [e]; exact le_self_add
    · push_neg at hg
      obtain ⟨j, hj⟩ := hUcov g (lt_of_le_of_lt hR₂0 hg)
      have hfj : far j g = PsiK ε f w (S7.toM g) :=
        Set.indicator_of_mem (show g ∈ U j ∩ {g | R₂ < Formalism.REAL.hs (S7.toM g)} from ⟨hj, hg⟩) _
      calc _ ≤ PsiK ε f w (S7.toM g) := psiK_ge f w g
        _ = far j g := hfj.symm
        _ ≤ ∑ j, far j g := Finset.single_le_sum (f := fun j => far j g) (fun _ _ => bot_le) (Finset.mem_univ j)
        _ ≤ _ := le_add_self
  unfold LevelF
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_add_left hmball, lintegral_finset_sum _ hmfar]
  refine ENNReal.add_lt_top.2 ⟨ball_est hn f s w R₂ hw1 hR₂1 (hL f hf), ?_⟩
  exact ENNReal.sum_lt_top.2 fun j _ => far_est hLC H hn s hs hL c'' hc0 hc1 j (hz j) (U j) (hUm j)
    (fun g k hg => hUK j g k hg) (hUτ j) R₂ hR₂1 hR₂' w hw1 hw2 f hf
end CompanionTheory.RgExh.Dec.L.AB
