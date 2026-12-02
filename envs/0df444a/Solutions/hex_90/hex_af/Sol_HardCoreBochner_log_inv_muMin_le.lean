-- Prove2me | solution 1 for HardCoreBochner.log_inv_muMin_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:41:42.554297+00:00
-- url     : https://prove2.me/submissions/57aa52c1-d120-4380-a8af-5cc3965d4349

import Definitions.hex_14.hex_bd.Def_mm_coupling
import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_95.hex_27.Def_HardCoreBochner_Mmat
import Definitions.hex_17.hex_67.Def_HardCoreBochner_avail
import Definitions.hex_94.hex_ec.Def_HardCoreBochner_lamMin
import Definitions.hex_13.hex_d2.Def_HardCoreBochner_muMin
import Theorems.hex_b7.hex_0e.Thm_HardCoreBochner_lamMin_le_neg_sqrt_two

section
namespace HardCoreBochner.Dev.HCM

open scoped BigOperators
open HardCoreBochner MarkovMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hc_empty : IsHardcore G (fun _ => false) := by
  intro v w _ h; simp at h

theorem Z_pos (lam : ℝ) (hlam : 0 < lam) : 0 < ∑ τ : V → Bool, hardcoreWeight G lam τ := by
  have hnn : ∀ τ, 0 ≤ hardcoreWeight G lam τ := by
    intro τ; unfold hardcoreWeight; split_ifs
    · positivity
    · exact le_rfl
  have h1 : hardcoreWeight G lam (fun _ => false) = 1 := by
    unfold hardcoreWeight; rw [if_pos (hc_empty G)]; simp
  calc (0:ℝ) < hardcoreWeight G lam (fun _ => false) := by rw [h1]; norm_num
    _ ≤ _ := Finset.single_le_sum (fun τ _ => hnn τ) (Finset.mem_univ _)

theorem w_pos (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) (h : IsHardcore G σ) :
    0 < hardcoreWeight G lam σ := by
  unfold hardcoreWeight; rw [if_pos h]; positivity

theorem mu_pos_iff (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) :
    0 < hardcoreDist G lam σ ↔ IsHardcore G σ := by
  unfold hardcoreDist
  constructor
  · intro h; by_contra hc
    unfold hardcoreWeight at h; rw [if_neg hc] at h; simp at h
  · intro h; exact div_pos (w_pos G lam hlam σ h) (Z_pos G lam hlam)

end HardCoreBochner.Dev.HCM

namespace HardCoreBochner

open scoped BigOperators

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Lg

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem weight_le (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) :
    MarkovMixing.hardcoreWeight G lam σ ≤ (max 1 lam) ^ Fintype.card V := by
  unfold MarkovMixing.hardcoreWeight
  split_ifs
  · calc lam ^ (Finset.univ.filter fun v : V => σ v = true).card ≤ (max 1 lam) ^ (Finset.univ.filter fun v : V => σ v = true).card :=
          pow_le_pow_left₀ hlam.le (le_max_right _ _) _
      _ ≤ (max 1 lam) ^ Fintype.card V := pow_le_pow_right₀ (le_max_left _ _) (by
          calc _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
            _ = _ := Finset.card_univ)
  · positivity

theorem Z_le (lam : ℝ) (hlam : 0 < lam) :
    ∑ τ : V → Bool, MarkovMixing.hardcoreWeight G lam τ ≤ (2 * max 1 lam) ^ Fintype.card V := by
  calc ∑ τ : V → Bool, MarkovMixing.hardcoreWeight G lam τ ≤ ∑ τ : V → Bool, (max 1 lam) ^ Fintype.card V :=
        Finset.sum_le_sum (fun τ _ => weight_le G lam hlam τ)
    _ = (2 : ℝ) ^ Fintype.card V * (max 1 lam) ^ Fintype.card V := by
        simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool]
    _ = _ := by rw [mul_pow]

theorem mu_ge (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) (hσ : MarkovMixing.IsHardcore G σ) :
    (min 1 lam) ^ Fintype.card V / (2 * max 1 lam) ^ Fintype.card V ≤ MarkovMixing.hardcoreDist G lam σ := by
  unfold MarkovMixing.hardcoreDist MarkovMixing.hardcoreWeight
  rw [if_pos hσ]
  have hZ := Z_le G lam hlam
  have hZp := Dev.HCM.Z_pos G lam hlam
  have hm : 0 < min 1 lam := lt_min one_pos hlam
  have hc : (Finset.univ.filter fun v : V => σ v = true).card ≤ Fintype.card V := by
    calc _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = _ := Finset.card_univ
  have h1 : (min 1 lam) ^ Fintype.card V ≤ lam ^ (Finset.univ.filter fun v : V => σ v = true).card :=
    calc (min 1 lam) ^ Fintype.card V ≤ (min 1 lam) ^ (Finset.univ.filter fun v : V => σ v = true).card :=
          pow_le_pow_of_le_one hm.le (min_le_left _ _) hc
      _ ≤ _ := pow_le_pow_left₀ hm.le (min_le_right _ _) _
  have hbig : 0 < (2 * max 1 lam) ^ Fintype.card V := by positivity
  calc (min 1 lam) ^ Fintype.card V / (2 * max 1 lam) ^ Fintype.card V
      ≤ lam ^ (Finset.univ.filter fun v : V => σ v = true).card / (2 * max 1 lam) ^ Fintype.card V :=
        div_le_div_of_nonneg_right h1 hbig.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hZp hZ

theorem lamMin_empty [IsEmpty V] : lamMin G = 0 := by
  unfold lamMin BlockBochner.lamMin
  rw [spectrum.of_subsingleton, Real.sInf_empty]

end Dev.Lg

theorem chk_log_inv_muMin_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (δ lam : ℝ), 0 < δ → δ < 1 → 0 < lam → 0 < -lamMin G - 1 →
        lam ≤ (1 - δ) / (-lamMin G - 1) →
        Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ≤
          C₀ * Fintype.card V * Real.log (1 + 1 / lam) := by
  have hL : 0 < Real.log 1.4 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨1 + (Real.log 4 + Real.log 5) / Real.log 1.4, by positivity, ?_⟩
  intro V _ _ G _ δ lam hδ0 hδ1 hlam hD hle
  have hlt : lamMin G < -1 := by linarith
  have hsq := lamMin_le_neg_sqrt_two G hlt
  have hs2 : (1.4:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hD4 : 0.4 < -lamMin G - 1 := by linarith
  have hlam25 : lam ≤ 2.5 := by
    rw [le_div_iff₀ hD] at hle
    nlinarith
  have hn : 1 ≤ Fintype.card V := by
    by_contra hc
    have : IsEmpty V := by
      rw [not_le, Nat.lt_one_iff, Fintype.card_eq_zero_iff] at hc; exact hc
    have := Dev.Lg.lamMin_empty G
    linarith
  have hm : 0 < min 1 lam := lt_min one_pos hlam
  have hMx : 0 < 2 * max 1 lam := by positivity
  set n := Fintype.card V with hnn
  set m0 := (min 1 lam) ^ n / (2 * max 1 lam) ^ n with hm0
  have hm0p : 0 < m0 := by positivity
  have hmu : m0 ≤ muMin (MarkovMixing.hardcoreDist G lam) := by
    unfold muMin
    haveI : Nonempty {σ : V → Bool // 0 < MarkovMixing.hardcoreDist G lam σ} :=
      ⟨⟨fun _ => false, (Dev.HCM.mu_pos_iff G lam hlam _).2 (Dev.HCM.hc_empty G)⟩⟩
    apply le_ciInf
    intro σ
    exact Dev.Lg.mu_ge G lam hlam σ.1 ((Dev.HCM.mu_pos_iff G lam hlam _).1 σ.2)
  have hlog1 : Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ≤ Real.log (4 / m0) :=
    Real.log_le_log (div_pos (by norm_num) (hm0p.trans_le hmu)) (div_le_div_of_nonneg_left (by norm_num) hm0p hmu)
  have hlog2 : Real.log (4 / m0) = Real.log 4 - (n * Real.log (min 1 lam) - n * Real.log (2 * max 1 lam)) := by
    rw [Real.log_div (by norm_num) hm0p.ne', hm0, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlog3 : Real.log (2 * max 1 lam) ≤ Real.log 5 := by
    apply Real.log_le_log hMx
    have : max 1 lam ≤ 2.5 := max_le (by norm_num) hlam25
    linarith
  have hl0 : 0 ≤ Real.log (1 + 1 / lam) := by
    apply Real.log_nonneg
    have : 0 < 1 / lam := by positivity
    linarith
  have hlog4 : -Real.log (min 1 lam) ≤ Real.log (1 + 1 / lam) := by
    by_cases h1 : 1 ≤ lam
    · rw [min_eq_left h1, Real.log_one]; simpa using hl0
    · rw [min_eq_right (not_le.mp h1).le, ← Real.log_inv]
      apply Real.log_le_log (by positivity)
      rw [one_div]; linarith
  have hlog5 : Real.log 1.4 ≤ Real.log (1 + 1 / lam) := by
    apply Real.log_le_log (by norm_num)
    have : 0.4 ≤ 1 / lam := by
      rw [le_div_iff₀ hlam]; linarith
    linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : (Real.log 4 + Real.log 5) ≤ (Real.log 4 + Real.log 5) / Real.log 1.4 * Real.log (1 + 1 / lam) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [hlog5, h4, h5]
  calc Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ≤ Real.log (4 / m0) := hlog1
    _ = Real.log 4 + n * (-Real.log (min 1 lam)) + n * Real.log (2 * max 1 lam) := by rw [hlog2]; ring
    _ ≤ n * Real.log 4 + n * Real.log (1 + 1 / lam) + n * Real.log 5 := by
        have := mul_le_mul_of_nonneg_left hlog4 (by linarith : (0:ℝ) ≤ n)
        have := mul_le_mul_of_nonneg_left hlog3 (by linarith : (0:ℝ) ≤ n)
        nlinarith
    _ ≤ (1 + (Real.log 4 + Real.log 5) / Real.log 1.4) * n * Real.log (1 + 1 / lam) := by
        have := mul_le_mul_of_nonneg_left hk (by linarith : (0:ℝ) ≤ n)
        nlinarith

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_log_inv_muMin_le := @HardCoreBochner.chk_log_inv_muMin_le
