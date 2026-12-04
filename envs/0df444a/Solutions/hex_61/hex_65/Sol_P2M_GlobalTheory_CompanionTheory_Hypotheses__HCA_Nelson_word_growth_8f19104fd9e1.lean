-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_word_growth_8f19104fd9e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:20:11.847519+00:00
-- url     : https://prove2.me/submissions/9a79d558-f4cd-419c-96ec-2deb6f7a9e50

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_31.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_nelson_word_growth_estimate_5550a39dc0dd
import Theorems.hex_31.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
theorem _root_.solution : ∀ {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ} (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ) (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (a : ℝ) (ha : 0 ≤ a) (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖) (V : Submodule ℂ M) [FiniteDimensional ℂ V] (hV : ∀ u ∈ V, (∑ i, X i * X i) u ∈ V), ∃ C : ℝ, 0 < C ∧ ∀ (l : List (Fin d)), ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ C ^ (l.length + 1) * l.length.factorial * ‖u‖ := by
  intro M _ _ d X c hc a ha hs V _ hV
  obtain ⟨s, hs0, hΔ⟩ := exists_sq_bound (∑ i, X i * X i) V
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ j, ∑ i, ∑ m, 2 * ‖c i j m‖ ≤ γ :=
    ⟨∑ j, ∑ i, ∑ m, 2 * ‖c i j m‖,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg zero_le_two (norm_nonneg _),
      fun j => Finset.single_le_sum (f := fun j => ∑ i, ∑ m, 2 * ‖c i j m‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg zero_le_two (norm_nonneg _)) (Finset.mem_univ j)⟩
  have hd0 : (0 : ℝ) ≤ a * d := mul_nonneg ha (Nat.cast_nonneg d)
  refine ⟨s + γ + a * d + 1, by linarith, fun l u hu => ?_⟩
  have h := nelson_word_growth_estimate X c hc a ha hs V hV γ s hs0 hγ0 hγ hΔ l.length l rfl u hu
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have hC1 : 1 ≤ s + γ + a * d + 1 := by linarith
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (pow_nonneg (by linarith) _) hC1) (Nat.cast_nonneg _)
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
