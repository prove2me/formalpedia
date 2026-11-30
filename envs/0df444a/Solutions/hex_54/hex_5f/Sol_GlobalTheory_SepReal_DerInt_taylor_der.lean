-- Prove2me | solution 1 for GlobalTheory.SepReal.DerInt.taylor_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:23.731007+00:00
-- url     : https://prove2.me/submissions/aa1bff0a-2c80-4da9-b3e1-f974be0c174e

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt
namespace GlobalTheory.SepReal.DerInt
theorem _root_.solution (f f1 f2 : ℝ → ℂ) (τ M : ℝ) (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ τ ^ 2) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f2 t‖ ≤ M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ‖f1 0‖ ≤ (2 + M) * τ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_refl _, zero_le_one⟩)
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f1 x - f1 0‖ ≤ M * (x - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (hf1 x).hasDerivWithinAt)
      (fun x hx => hM x (Set.Ico_subset_Icc_self hx))
  have hg : ∀ x : ℝ, HasDerivAt (fun s : ℝ => f s - (s : ℂ) * f1 0) (f1 x - f1 0) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
      have := (hasDerivAt_id x).ofReal_comp
      convert this using 1
      · rfl
      · exact Complex.ofReal_one.symm
    have h2 := (hf x).sub (h1.mul_const (f1 0))
    rw [one_mul] at h2
    exact h2
  have hd2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := τ) (C := M * τ)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => by
      have := hd1 x ⟨hx.1, (hx.2.le.trans hτ1)⟩
      calc _ ≤ M * (x - 0) := this
        _ ≤ M * τ := by gcongr; linarith [hx.2]) τ ⟨hτ0.le, le_rfl⟩
  have hfτ := hS τ ⟨hτ0.le, hτ1⟩
  have hf0 := hS 0 ⟨le_rfl, zero_le_one⟩
  have e : (τ : ℂ) * f1 0 = (f τ - f 0) - ((f τ - (τ : ℂ) * f1 0) - (f 0 - ((0 : ℝ) : ℂ) * f1 0)) := by
    push_cast; ring
  have hn : ‖(τ : ℂ) * f1 0‖ = τ * ‖f1 0‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hb : τ * ‖f1 0‖ ≤ τ ^ 2 + τ ^ 2 + M * τ * (τ - 0) := by
    rw [← hn, e]
    calc _ ≤ ‖f τ - f 0‖ + ‖(f τ - (τ : ℂ) * f1 0) - (f 0 - ((0 : ℝ) : ℂ) * f1 0)‖ := norm_sub_le _ _
      _ ≤ (‖f τ‖ + ‖f 0‖) + M * τ * (τ - 0) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have : τ * ‖f1 0‖ ≤ τ * ((2 + M) * τ) := by nlinarith
  exact le_of_mul_le_mul_left this hτ0
end GlobalTheory.SepReal.DerInt
