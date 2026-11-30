-- Prove2me | solution 1 for PI.FoldUnfold.UnitaryGroupMassFormula.foldUnfold_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:32.12498+00:00
-- url     : https://prove2.me/submissions/a43006bd-e867-408a-b915-18f363cacca8

import Mathlib
import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_FoldUnfold
import Definitions.hex_fa.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingIdentity_FoldUnfoldMain
import Theorems.hex_42.hex_d0.Thm_PI_FoldUnfold_UnitaryGroupMassFormula_count_ae_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Pointwise
open PI PI.FoldUnfold PI.FoldUnfold.UnitaryGroupMassFormula
namespace PI.FoldUnfold.UnitaryGroupMassFormula
theorem _root_.solution : PI.FoldUnfold.FoldUnfold := by
  intro G _ _ _ μ _ Γ S _ hSΓ F hF FΓ hFΓ D hD f hf hfS
  haveI : Countable S := Function.Injective.countable (Subgroup.inclusion_injective hSΓ)
  haveI : Countable D := Function.Injective.countable
    (f := fun d : D => (⟨d.1, hD.1 d.2⟩ : Γ)) (fun a b h => Subtype.ext (congrArg (fun γ : Γ => (γ : G)) h))

  have hpt : ∀ᵐ x ∂μ, ∑' γ : Γ, F.indicator f ((γ : G) * x) = ∑' δ : D, f ((δ : G) * x) := by
    have hA : ∀ᵐ x ∂μ, ∀ δ : D,
        ∑' s : S, F.indicator (fun _ => (1 : ℝ≥0∞)) ((s : G) * ((δ : G) * x)) = 1 := by
      rw [ae_all_iff]
      intro δ
      exact (measurePreserving_mul_left μ (δ : G)).quasiMeasurePreserving.ae (count_ae_one μ S F hF)
    filter_upwards [hA] with x hx
    let e : S × D → Γ := fun p => ⟨(p.1 : G) * p.2, Γ.mul_mem (hSΓ p.1.2) (hD.1 p.2.2)⟩
    have he : Function.Bijective e := by
      constructor
      · rintro ⟨s, δ⟩ ⟨s', δ'⟩ h
        have hγ : ((s : G) * δ) ∈ Γ := Γ.mul_mem (hSΓ s.2) (hD.1 δ.2)
        obtain ⟨q, _, hq⟩ := hD.2 _ hγ
        have h1 := hq (s, δ) rfl
        have h2 := hq (s', δ') (congrArg Subtype.val h).symm
        exact h1.trans h2.symm
      · intro γ
        obtain ⟨q, hq, _⟩ := hD.2 γ γ.2
        exact ⟨q, Subtype.ext hq⟩
    rw [← (Equiv.ofBijective e he).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun δ => ?_
    calc _ = ∑' s : S, F.indicator (fun _ => (1 : ℝ≥0∞)) ((s : G) * ((δ : G) * x)) * f ((δ : G) * x) := by
          refine tsum_congr fun s => ?_
          show F.indicator f ((s : G) * δ * x) = _
          rw [mul_assoc, ← hfS s s.2 ((δ : G) * x)]
          by_cases hm : (s : G) * ((δ : G) * x) ∈ F
          · simp [Set.indicator_of_mem hm]
          · simp [Set.indicator_of_notMem hm]
      _ = f ((δ : G) * x) := by rw [ENNReal.tsum_mul_right, hx δ, one_mul]
  rw [← lintegral_indicator₀ hF.nullMeasurableSet, hFΓ.lintegral_eq_tsum'' (F.indicator f),
    ← lintegral_tsum]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hpt] with x hx
    exact hx.symm
  · intro γ
    have h1 : AEMeasurable (F.indicator f) μ := hf.aemeasurable.indicator₀ hF.nullMeasurableSet
    exact (h1.comp_quasiMeasurePreserving
      (measurePreserving_mul_left μ (γ : G)).quasiMeasurePreserving).restrict
end PI.FoldUnfold.UnitaryGroupMassFormula
