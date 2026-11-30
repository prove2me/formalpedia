-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.fubini_smp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:55:13.871337+00:00
-- url     : https://prove2.me/submissions/9ffb7b3f-51e1-47fc-a180-b6b72f04441d

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_f4.hex_4a.Thm_PositivityTheory_KB_CentralizerFixed_smp_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {q : ℕ} {Φ : ℝ → (Fin q → ℝ) → ℝ}
    (hΦ : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => Φ p.1 p.2) (Set.univ ×ˢ Smp q)) :
    ∫ t in Smp q, ∫ τ in (0 : ℝ)..1, Φ τ t = ∫ τ in (0 : ℝ)..1, ∫ t in Smp q, Φ τ t := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : IntegrableOn (fun p : (Fin q → ℝ) × ℝ => Φ p.2 p.1) (Smp q ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.integrableOn_compact ((smp_compact q).prod isCompact_Icc) ?_
    exact hΦ.comp (s := Smp q ×ˢ Set.Icc (0 : ℝ) 1)
      (Continuous.continuousOn (by fun_prop : Continuous fun p : (Fin q → ℝ) × ℝ => (p.2, p.1)))
      (fun p hp => ⟨trivial, hp.1⟩)
  have hint' : Integrable (Function.uncurry fun (t : Fin q → ℝ) (τ : ℝ) => Φ τ t)
      ((volume.restrict (Smp q)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hint.mono_set (Set.prod_mono le_rfl Set.Ioc_subset_Icc_self)
  exact integral_integral_swap hint'
end PositivityTheory.KB.CentralizerFixed
