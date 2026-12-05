-- Prove2me | solution 1 for GlobalTheory.T.siegel_cone_integral_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:17:29.753221+00:00
-- url     : https://prove2.me/submissions/b7484bd2-813d-4f99-a24b-62a15b2ab7bc

import Mathlib
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_75.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFiniteStatement
import Theorems.hex_5c.hex_fd.Thm_GlobalTheory_SiegelSet_ConeDecay_le_of_mem_cone
import Theorems.hex_1a.hex_fe.Thm_GlobalTheory_SiegelSet_ConeDecay_lintegral_pi_prod
import Theorems.hex_49.hex_8f.Thm_GlobalTheory_SiegelSet_ConeDecay_measurableSet_cone
import Theorems.hex_d8.hex_4b.Thm_GlobalTheory_SiegelSet_ConeDecay_pointwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory
open scoped ENNReal
open GlobalTheory.SiegelSet.ConeDecay
theorem GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top : ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) {c : ℝ}, 0 < c →
    ∃ L : ℕ, ∫⁻ t in GlobalTheory.SiegelSet.cone r c, ENNReal.ofReal ((1 + ∏ i, t i) ^ L)⁻¹ *
      ENNReal.ofReal ((GlobalTheory.SiegelSet.modulus F n t * ∏ i, t i)⁻¹) < ⊤ := by
  intro F _ _ n r c hc
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * Module.finrank ℚ F * (n + 2 * r + 1) + 1 := ⟨_, rfl⟩
  have hb : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min c 1 ^ r := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ pow_pos hb r
  have hm1 : m ≤ 1 := hmdef ▸ pow_le_one₀ hb.le (min_le_right _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = m⁻¹ ^ K / (m ^ r) ^ (K + 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ div_nonneg (pow_nonneg (inv_nonneg.2 hm.le) _) (pow_nonneg (pow_nonneg hm.le _) _)
  refine ⟨(K + 2) * r, ?_⟩
  have hmeas := measurableSet_cone r c
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (C * (1 + x ^ 2)⁻¹) := by fun_prop
  have hprod : ∫⁻ t : Fin r → ℝ, ∏ j, ENNReal.ofReal (C * (1 + t j ^ 2)⁻¹) =
      ∏ _j : Fin r, ∫⁻ x : ℝ, ENNReal.ofReal (C * (1 + x ^ 2)⁻¹) :=
    lintegral_pi_prod (E := fun _ => ℝ) (μ := fun _ => volume) (f := fun _ x => ENNReal.ofReal (C * (1 + x ^ 2)⁻¹))
      (fun _ => hg.aemeasurable)
  have hone : ∫⁻ x : ℝ, ENNReal.ofReal (C * (1 + x ^ 2)⁻¹) < ⊤ :=
    (integrable_inv_one_add_sq.const_mul C).lintegral_lt_top
  calc _ ≤ ∫⁻ t in GlobalTheory.SiegelSet.cone r c, ∏ j, ENNReal.ofReal (C * (1 + t j ^ 2)⁻¹) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun t ht => ?_))
        have hpos : ∀ i, 0 < t i := ht.1
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one
            (Finset.prod_nonneg fun i _ => (hpos i).le)) _)),
          ← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun j => C * (1 + t j ^ 2)⁻¹)
            (fun j _ => mul_nonneg hC0 (by positivity))]
        refine ENNReal.ofReal_le_ofReal ?_
        have := pointwise (Module.finrank ℚ F) n r K hK hm hm1 (t := t) (fun i => hmdef ▸ le_of_mem_cone hc ht i)
        rw [← hC] at this
        exact this
    _ ≤ ∫⁻ t : Fin r → ℝ, ∏ j, ENNReal.ofReal (C * (1 + t j ^ 2)⁻¹) := setLIntegral_le_lintegral _ _
    _ = ∏ _j : Fin r, ∫⁻ x : ℝ, ENNReal.ofReal (C * (1 + x ^ 2)⁻¹) := hprod
    _ < ⊤ := ENNReal.prod_lt_top fun _ _ => hone
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) {c : ℝ}, 0 < c → ∃ L : ℕ,
    ∫⁻ t in GlobalTheory.SiegelSet.cone r c, ENNReal.ofReal ((1 + ∏ i, t i) ^ L)⁻¹ *
      ENNReal.ofReal ((GlobalTheory.SiegelSet.modulus F n t * ∏ i, t i)⁻¹) < ⊤ := by
  first | exact @GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top | exact GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top | (intros; apply GlobalTheory.SiegelSet.lintegral_cone_decay_lt_top <;> assumption)
