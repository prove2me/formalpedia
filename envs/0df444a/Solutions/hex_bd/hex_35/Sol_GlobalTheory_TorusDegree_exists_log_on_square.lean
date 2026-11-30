-- Prove2me | solution 1 for GlobalTheory.TorusDegree.exists_log_on_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:37.748558+00:00
-- url     : https://prove2.me/submissions/2adcf62b-e751-4fa6-849c-3553a8b33f39

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree
namespace GlobalTheory.TorusDegree
theorem _root_.solution (f : ℝ × ℝ → ℂ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f v ≠ 0) :
    ∃ g : ℝ × ℝ → ℂ, Continuous g ∧
      ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Complex.exp (g v) = f v := by
  let p : ℝ × ℝ → ℝ × ℝ := fun v =>
    ((projIcc (0 : ℝ) 1 zero_le_one v.1 : ℝ), (projIcc (0 : ℝ) 1 zero_le_one v.2 : ℝ))
  have hp : Continuous p :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hm : ∀ v, p v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun v =>
    ⟨(projIcc (0 : ℝ) 1 zero_le_one v.1).2, (projIcc (0 : ℝ) 1 zero_le_one v.2).2⟩
  have hc : Continuous (fun v => f (p v)) := hf.comp_continuous hp hm
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun v => f (p v), hc⟩ : C(ℝ × ℝ, ℂ)) (a₀ := 0) (Complex.exp_log (h0 _ (hm 0)))
    (fun v => h0 _ (hm v))
  refine ⟨F, F.continuous, fun v hv => ?_⟩
  have h1 : Complex.exp (F v) = f (p v) := congrFun hF v
  have h2 : p v = v := by
    simp only [p, projIcc_of_mem _ hv.1, projIcc_of_mem _ hv.2]
  rw [h1, h2]
end GlobalTheory.TorusDegree
