-- Prove2me | solution 1 for NUS.miss_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:31.537367+00:00
-- url     : https://prove2.me/submissions/9ea7a540-83c5-4a1f-8e37-29665155beac

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_82.hex_f1.Thm_NUS_Bernoulli_expect_mono
import Theorems.hex_48.hex_9e.Thm_NUS_Bernoulli_expect_const
import Theorems.hex_99.hex_1b.Thm_NUS_Bernoulli_expect_add
import Theorems.hex_fe.hex_7f.Thm_NUS_Bernoulli_expect_sub
import Theorems.hex_34.hex_53.Thm_NUS_Bernoulli_expect_const_mul
import Theorems.hex_48.hex_20.Thm_NUS_Bernoulli_expect_sum
import Theorems.hex_aa.hex_4d.Thm_NUS_Bernoulli_expect_cylinder
import Theorems.hex_c7.hex_21.Thm_NUS_Bernoulli_expect_split
import Theorems.hex_57.hex_5c.Thm_NUS_half_le_one_sub_pow
import Theorems.hex_42.hex_7c.Thm_NUS_lin_le_one_sub_pow
import Theorems.hex_a8.hex_9f.Thm_NUS_one_sub_pow_le_exp
import Theorems.hex_5b.hex_2f.Thm_NUS_Bernoulli_efron_stein
import Theorems.hex_83.hex_c1.Thm_NUS_sym2_mem_image_product
import Theorems.hex_32.hex_fb.Thm_NUS_mem_offSide
import Theorems.hex_12.hex_02.Thm_NUS_mem_covSet
import Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet
import Theorems.hex_fb.hex_b1.Thm_NUS_coveredSet_update_subset
import Theorems.hex_b2.hex_69.Thm_NUS_card_loseSet
import Theorems.hex_29.hex_24.Thm_NUS_card_loseSet_le_two
import Theorems.hex_61.hex_1c.Thm_NUS_sum_card_loseSet_le
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open Bernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (R : Finset (Configuration V)) (σ : V → Bool)
    (hret : ∀ c ∈ R, σ c.j = true ∧ ∀ v ∈ c.τ, σ v = false)
    (hj : Set.InjOn Configuration.j (R : Set (Configuration V)))
    (hτ : Set.InjOn Configuration.τ (R : Set (Configuration V)))
    {ρ : ℝ} (hρ : 0 < ρ) (hRcard : ρ ≤ (R.card : ℝ)) :
    expect θ (fun ω : V → Bool =>
        if ∃ c ∈ R, ω c.j = true ∧ ∃ v ∈ c.τ, ω v = true then (0 : ℝ) else 1)
      ≤ 8 / min (Real.sqrt (ρ / 2) / 2) (θ * ρ / 4)
        + Real.exp (-(θ * min (Real.sqrt (ρ / 2) / 2) (θ * ρ / 4) / 2)) := by
  classical
  set μ₀ := min (Real.sqrt (ρ / 2) / 2) (θ * ρ / 4) with hμ₀def
  have hμ₀pos : 0 < μ₀ := by
    apply lt_min
    · exact div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
    · exact div_pos (mul_pos hθ0 hρ) (by norm_num)
  set Z : (V → Bool) → ℝ := fun ω => ((coveredSet R σ ω).card : ℝ) with hZdef
  set μ := expect θ Z with hμdef
  -- Step I: the exact formula for μ.
  have hZsum : ∀ ω : V → Bool, Z ω = ∑ v ∈ offSide σ,
      (if ∃ u ∈ covSet R v, ω u = true then (1 : ℝ) else 0) := by
    intro ω
    simp only [hZdef]
    unfold coveredSet
    rw [Finset.card_filter]
    push_cast
    rfl
  have hμeq : μ = ∑ v ∈ offSide σ, (1 - (1 - θ) ^ (covSet R v).card) := by
    rw [hμdef]
    rw [show Z = (fun ω : V → Bool => ∑ v ∈ offSide σ,
      (if ∃ u ∈ covSet R v, ω u = true then (1 : ℝ) else 0)) from funext hZsum]
    rw [expect_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpt : ∀ ω : V → Bool, (if ∃ u ∈ covSet R v, ω u = true then (1 : ℝ) else 0)
        = 1 - (if (∀ i ∈ (∅ : Finset V), ω i = true) ∧ (∀ i ∈ covSet R v, ω i = false)
            then (1 : ℝ) else 0) := by
      intro ω
      by_cases h : ∃ u ∈ covSet R v, ω u = true
      · have hncyl : ¬ ((∀ i ∈ (∅ : Finset V), ω i = true)
            ∧ (∀ i ∈ covSet R v, ω i = false)) := by
          rintro ⟨-, hall⟩
          obtain ⟨u, hu, huu⟩ := h
          rw [hall u hu] at huu
          exact Bool.noConfusion huu
        rw [if_pos h, if_neg hncyl]
        norm_num
      · rw [if_neg h]
        push Not at h
        have hcyl : (∀ i ∈ (∅ : Finset V), ω i = true)
            ∧ (∀ i ∈ covSet R v, ω i = false) := by
          refine ⟨by simp, fun i hi => ?_⟩
          simpa using h i hi
        rw [if_pos hcyl]
        norm_num
    rw [show (fun ω : V → Bool => if ∃ u ∈ covSet R v, ω u = true then (1 : ℝ) else 0)
      = (fun ω : V → Bool => 1 - (if (∀ i ∈ (∅ : Finset V), ω i = true)
          ∧ (∀ i ∈ covSet R v, ω i = false) then (1 : ℝ) else 0)) from funext hpt]
    rw [expect_sub, expect_const,
      expect_cylinder θ ∅ (covSet R v) (Finset.disjoint_empty_left _)]
    simp
  -- Step II: μ ≥ μ₀.
  have hterm_nonneg : ∀ d : ℕ, (0 : ℝ) ≤ 1 - (1 - θ) ^ d := by
    intro d
    have h1 : (1 - θ) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  set H := (offSide σ).filter (fun v => 1 ≤ θ * ((covSet R v).card : ℝ)) with hHdef
  set Hc := (offSide σ).filter (fun v => ¬ 1 ≤ θ * ((covSet R v).card : ℝ)) with hHcdef
  have hμsplit : μ = (∑ v ∈ H, (1 - (1 - θ) ^ (covSet R v).card))
      + ∑ v ∈ Hc, (1 - (1 - θ) ^ (covSet R v).card) := by
    rw [hμeq, hHdef, hHcdef]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hμ0 : μ₀ ≤ μ := by
    by_cases hcase : ρ / 2 ≤ ((H.card : ℝ)) ^ 2
    · -- many high-degree vertices
      have h1 : (H.card : ℝ) / 2 ≤ ∑ v ∈ H, (1 - (1 - θ) ^ (covSet R v).card) := by
        have h2 : ∀ v ∈ H, (1 / 2 : ℝ) ≤ 1 - (1 - θ) ^ (covSet R v).card := by
          intro v hv
          rw [hHdef] at hv
          exact half_le_one_sub_pow hθ0.le hθ1 (Finset.mem_filter.mp hv).2
        have h3 := Finset.sum_le_sum h2
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        linarith
      have hsqrt : Real.sqrt (ρ / 2) ≤ (H.card : ℝ) := by
        have h2 : Real.sqrt (ρ / 2) ≤ Real.sqrt (((H.card : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hcase
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hrest : 0 ≤ ∑ v ∈ Hc, (1 - (1 - θ) ^ (covSet R v).card) :=
        Finset.sum_nonneg fun v _ => hterm_nonneg _
      calc μ₀ ≤ Real.sqrt (ρ / 2) / 2 := min_le_left _ _
        _ ≤ (H.card : ℝ) / 2 := by linarith
        _ ≤ ∑ v ∈ H, (1 - (1 - θ) ^ (covSet R v).card) := h1
        _ ≤ μ := by rw [hμsplit]; linarith
    · -- few high-degree vertices: double counting
      push Not at hcase
      have hcapped : ((R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card : ℝ)
          ≤ ((H.card : ℝ)) ^ 2 := by
        have h1 : (R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card
            ≤ ((H ×ˢ H).image (fun p : V × V => s(p.1, p.2))).card := by
          apply Finset.card_le_card_of_injOn Configuration.τ
          · intro c hc
            exact sym2_mem_image_product H c.τ (Finset.mem_filter.mp hc).2
          · exact hτ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have h2 : ((H ×ˢ H).image (fun p : V × V => s(p.1, p.2))).card ≤ (H ×ˢ H).card :=
          Finset.card_image_le
        have h3 : (H ×ˢ H).card = H.card * H.card := Finset.card_product _ _
        have h4 : (R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card ≤ H.card * H.card := by
          omega
        calc ((R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card : ℝ)
            ≤ (H.card : ℝ) * H.card := by exact_mod_cast h4
          _ = ((H.card : ℝ)) ^ 2 := by ring
      have hcard_cov : ∀ v : V, (covSet R v).card = (R.filter (fun c => v ∈ c.τ)).card :=
        fun v => Finset.card_image_of_injOn
          (hj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      have hdouble : ((R.filter (fun c => ¬ ∀ v ∈ c.τ, v ∈ H)).card : ℕ)
          ≤ ∑ v ∈ Hc, (covSet R v).card := by
        calc (R.filter (fun c => ¬ ∀ v ∈ c.τ, v ∈ H)).card
            = ∑ c ∈ R, if ¬ ∀ v ∈ c.τ, v ∈ H then 1 else 0 := Finset.card_filter _ _
          _ ≤ ∑ c ∈ R, (Hc.filter (fun v => v ∈ c.τ)).card := by
              apply Finset.sum_le_sum
              intro c hcR
              by_cases hcap : ∀ v ∈ c.τ, v ∈ H
              · have hnone : ¬ ∃ v ∈ c.τ, v ∉ H := by
                  rintro ⟨v, hvτ, hvH⟩
                  exact hvH (hcap v hvτ)
                simp [hnone]
              · have hncap : ¬ ∀ v ∈ c.τ, v ∈ H := hcap
                push Not at hcap
                obtain ⟨v, hvτ, hvH⟩ := hcap
                rw [if_pos hncap]
                refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨?_, hvτ⟩⟩
                have hoff : σ v = false := (hret c hcR).2 v hvτ
                rw [hHcdef, Finset.mem_filter, mem_offSide]
                refine ⟨hoff, fun hpred => hvH ?_⟩
                rw [hHdef, Finset.mem_filter, mem_offSide]
                exact ⟨hoff, hpred⟩
          _ = ∑ v ∈ Hc, (R.filter (fun c => v ∈ c.τ)).card := by
              simp only [Finset.card_filter]
              exact Finset.sum_comm
          _ = ∑ v ∈ Hc, (covSet R v).card := by
              exact Finset.sum_congr rfl fun v _ => (hcard_cov v).symm
      have hfil : (R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card
          + (R.filter (fun c => ¬ ∀ v ∈ c.τ, v ∈ H)).card = R.card :=
        Finset.card_filter_add_card_filter_not _
      have hsum_ge : ρ / 2 ≤ ∑ v ∈ Hc, ((covSet R v).card : ℝ) := by
        have h2 : ((R.filter (fun c => ¬ ∀ v ∈ c.τ, v ∈ H)).card : ℝ)
            ≤ ∑ v ∈ Hc, ((covSet R v).card : ℝ) := by
          have := hdouble
          exact_mod_cast this
        have h3 : ((R.filter (fun c => ∀ v ∈ c.τ, v ∈ H)).card : ℝ)
            + ((R.filter (fun c => ¬ ∀ v ∈ c.τ, v ∈ H)).card : ℝ) = (R.card : ℝ) := by
          exact_mod_cast hfil
        linarith
      have hHc_term : ∀ v ∈ Hc, θ * ((covSet R v).card : ℝ) / 2
          ≤ 1 - (1 - θ) ^ (covSet R v).card := by
        intro v hv
        have hnp := (Finset.mem_filter.mp (hHcdef ▸ hv)).2
        push Not at hnp
        exact lin_le_one_sub_pow hθ0.le hθ1 hnp.le
      have hB : θ * ρ / 4 ≤ μ := by
        have h1 := Finset.sum_le_sum hHc_term
        have h2 : ∑ v ∈ Hc, θ * ((covSet R v).card : ℝ) / 2
            = θ / 2 * ∑ v ∈ Hc, ((covSet R v).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
        have h3 : θ / 2 * (ρ / 2) ≤ θ / 2 * ∑ v ∈ Hc, ((covSet R v).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        have h4 : 0 ≤ ∑ v ∈ H, (1 - (1 - θ) ^ (covSet R v).card) :=
          Finset.sum_nonneg fun v _ => hterm_nonneg _
        rw [hμsplit]
        nlinarith
      exact le_trans (min_le_right _ _) hB
  have hμpos : 0 < μ := lt_of_lt_of_le hμ₀pos hμ0
  -- Step III: Var(Z) ≤ 2μ via Efron–Stein.
  have hvar : var θ Z ≤ 2 * μ := by
    refine le_trans (efron_stein θ hθ0.le hθ1 Z) ?_
    have hpt : ∀ ω : V → Bool,
        (∑ u : V, (Z ω - Z (Function.update ω u false)) ^ 2) ≤ 2 * Z ω := by
      intro ω
      have hcast : ∀ u : V, Z ω - Z (Function.update ω u false)
          = ((loseSet R σ ω u).card : ℝ) := by
        intro u
        simp only [hZdef]
        rw [card_loseSet R σ ω u,
          Nat.cast_sub (Finset.card_le_card (coveredSet_update_subset R σ ω u))]
      calc ∑ u : V, (Z ω - Z (Function.update ω u false)) ^ 2
          = ∑ u : V, ((loseSet R σ ω u).card : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun u _ => by rw [hcast u]
        _ ≤ ∑ u : V, 2 * ((loseSet R σ ω u).card : ℝ) := by
            apply Finset.sum_le_sum
            intro u _
            have h2 : ((loseSet R σ ω u).card : ℝ) ≤ 2 := by
              exact_mod_cast card_loseSet_le_two hj σ ω u
            have h0 : (0 : ℝ) ≤ ((loseSet R σ ω u).card : ℝ) := by positivity
            nlinarith
        _ = 2 * ∑ u : V, ((loseSet R σ ω u).card : ℝ) := by rw [Finset.mul_sum]
        _ ≤ 2 * Z ω := by
            have hc : (∑ u : V, ((loseSet R σ ω u).card : ℝ))
                ≤ ((coveredSet R σ ω).card : ℝ) := by
              exact_mod_cast sum_card_loseSet_le R σ ω
            simp only [hZdef]
            linarith
    calc expect θ (fun ω => ∑ u : V, (Z ω - Z (Function.update ω u false)) ^ 2)
        ≤ expect θ (fun ω => 2 * Z ω) := expect_mono hθ0.le hθ1 hpt
      _ = 2 * μ := by rw [expect_const_mul, ← hμdef]
  -- Step IV: Chebyshev.
  have hcheb : expect θ (fun ω => if Z ω < μ / 2 then (1 : ℝ) else 0) ≤ 8 / μ₀ := by
    have hμne : μ ≠ 0 := ne_of_gt hμpos
    have hpt : ∀ ω : V → Bool, (if Z ω < μ / 2 then (1 : ℝ) else 0)
        ≤ 4 / μ ^ 2 * (Z ω - μ) ^ 2 := by
      intro ω
      by_cases h : Z ω < μ / 2
      · rw [if_pos h]
        have h1 : μ / 2 ≤ μ - Z ω := by
          have h0 : (0 : ℝ) ≤ Z ω := by simp only [hZdef]; positivity
          linarith
        have h2 : (μ / 2) ^ 2 ≤ (Z ω - μ) ^ 2 := by
          rw [show (Z ω - μ) ^ 2 = (μ - Z ω) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) h1 2
        have h3 : 4 / μ ^ 2 * (μ / 2) ^ 2 = 1 := by
          field_simp
          ring
        calc (1 : ℝ) = 4 / μ ^ 2 * (μ / 2) ^ 2 := h3.symm
          _ ≤ 4 / μ ^ 2 * (Z ω - μ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      · rw [if_neg h]
        positivity
    calc expect θ (fun ω => if Z ω < μ / 2 then (1 : ℝ) else 0)
        ≤ expect θ (fun ω => 4 / μ ^ 2 * (Z ω - μ) ^ 2) := expect_mono hθ0.le hθ1 hpt
      _ = 4 / μ ^ 2 * var θ Z := by
          rw [expect_const_mul, hμdef]
          rfl
      _ ≤ 4 / μ ^ 2 * (2 * μ) := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = 8 / μ := by
          field_simp
          ring
      _ ≤ 8 / μ₀ := div_le_div_of_nonneg_left (by norm_num) hμ₀pos hμ0
  -- Step V: conditional bound on {all covered vertices off} ∩ {Z ≥ μ/2}.
  have hσall : ∀ {v u : V}, u ∈ covSet R v → σ u = true := by
    intro v u hu
    obtain ⟨c, hcR, _, hcj⟩ := mem_covSet.mp hu
    rw [← hcj]
    exact (hret c hcR).1
  have hcond : expect θ (fun ω : V → Bool =>
      if (∀ v ∈ coveredSet R σ ω, ω v = false) ∧ μ / 2 ≤ Z ω then (1 : ℝ) else 0)
      ≤ Real.exp (-(θ * μ₀ / 2)) := by
    rw [expect_split θ (fun v => σ v = true)]
    have houter : ∀ a : {i : V // σ i = true} → Bool,
        expect θ (fun b : {i : V // ¬ σ i = true} → Bool =>
          if (∀ v ∈ coveredSet R σ (merge (fun v => σ v = true) a b),
              (merge (fun v => σ v = true) a b) v = false)
            ∧ μ / 2 ≤ Z (merge (fun v => σ v = true) a b) then (1 : ℝ) else 0)
        ≤ Real.exp (-(θ * μ / 2)) := by
      intro a
      set ω₀ : V → Bool := merge (fun v => σ v = true) a (fun _ => false) with hω₀
      set Wa := coveredSet R σ ω₀ with hWa
      have hkey : ∀ (b : {i : V // ¬ σ i = true} → Bool) (u : V) (hu : σ u = true),
          merge (fun v => σ v = true) a b u = ω₀ u := by
        intro b u hu
        rw [hω₀]
        unfold merge
        rw [dif_pos hu, dif_pos hu]
      have hkey2 : ∀ (b : {i : V // ¬ σ i = true} → Bool) (i : {i : V // ¬ σ i = true}),
          merge (fun v => σ v = true) a b ↑i = b i := by
        intro b i
        unfold merge
        rw [dif_neg i.2]
      have hWeq : ∀ b : {i : V // ¬ σ i = true} → Bool,
          coveredSet R σ (merge (fun v => σ v = true) a b) = Wa := by
        intro b
        rw [hWa]
        unfold coveredSet
        apply Finset.filter_congr
        intro v _
        constructor
        · rintro ⟨u, hu, huu⟩
          refine ⟨u, hu, ?_⟩
          rw [← hkey b u (hσall hu)]
          exact huu
        · rintro ⟨u, hu, huu⟩
          refine ⟨u, hu, ?_⟩
          rw [hkey b u (hσall hu)]
          exact huu
      have hZeq : ∀ b : {i : V // ¬ σ i = true} → Bool,
          Z (merge (fun v => σ v = true) a b) = (Wa.card : ℝ) := by
        intro b
        simp only [hZdef]
        rw [hWeq b]
      have hWnp : ∀ v ∈ Wa, ¬ σ v = true := by
        intro v hv
        have h1 := (mem_coveredSet.mp (hWa ▸ hv)).1
        simp [h1]
      by_cases hbig : μ / 2 ≤ (Wa.card : ℝ)
      · have hfun : (fun b : {i : V // ¬ σ i = true} → Bool =>
            if (∀ v ∈ coveredSet R σ (merge (fun v => σ v = true) a b),
                (merge (fun v => σ v = true) a b) v = false)
              ∧ μ / 2 ≤ Z (merge (fun v => σ v = true) a b) then (1 : ℝ) else 0)
            = fun b => if (∀ i ∈ (∅ : Finset {i : V // ¬ σ i = true}), b i = true)
              ∧ (∀ i ∈ Wa.subtype (fun v => ¬ σ v = true), b i = false)
              then (1 : ℝ) else 0 := by
          funext b
          apply if_congr _ rfl rfl
          rw [hWeq b, hZeq b]
          constructor
          · rintro ⟨hall, -⟩
            refine ⟨by simp, fun i hi => ?_⟩
            rw [← hkey2 b i]
            exact hall _ (Finset.mem_subtype.mp hi)
          · rintro ⟨-, hall⟩
            refine ⟨fun v hv => ?_, hbig⟩
            exact (hkey2 b ⟨v, hWnp v hv⟩).trans
              (hall ⟨v, hWnp v hv⟩ (Finset.mem_subtype.mpr hv))
        rw [hfun, expect_cylinder θ ∅ (Wa.subtype (fun v => ¬ σ v = true))
          (Finset.disjoint_empty_left _)]
        have hcards : (Wa.subtype (fun v => ¬ σ v = true)).card = Wa.card := by
          rw [Finset.card_subtype, Finset.filter_true_of_mem hWnp]
        rw [hcards]
        simp only [Finset.card_empty, pow_zero, one_mul]
        calc (1 - θ) ^ Wa.card ≤ Real.exp (-(θ * Wa.card)) :=
            one_sub_pow_le_exp hθ0.le hθ1 _
          _ ≤ Real.exp (-(θ * μ / 2)) := by
              rw [Real.exp_le_exp]
              have h5 : θ * (μ / 2) ≤ θ * (Wa.card : ℝ) :=
                mul_le_mul_of_nonneg_left hbig hθ0.le
              linarith
      · have hfun : (fun b : {i : V // ¬ σ i = true} → Bool =>
            if (∀ v ∈ coveredSet R σ (merge (fun v => σ v = true) a b),
                (merge (fun v => σ v = true) a b) v = false)
              ∧ μ / 2 ≤ Z (merge (fun v => σ v = true) a b) then (1 : ℝ) else 0)
            = fun _ => (0 : ℝ) := by
          funext b
          rw [if_neg]
          rintro ⟨-, hZb⟩
          rw [hZeq b] at hZb
          exact hbig hZb
        rw [hfun, expect_const]
        positivity
    calc expect θ (fun a : {i : V // σ i = true} → Bool =>
          expect θ (fun b : {i : V // ¬ σ i = true} → Bool =>
            (fun ω : V → Bool => if (∀ v ∈ coveredSet R σ ω, ω v = false)
              ∧ μ / 2 ≤ Z ω then (1 : ℝ) else 0) (merge (fun v => σ v = true) a b)))
        ≤ expect θ (fun _ : {i : V // σ i = true} → Bool => Real.exp (-(θ * μ / 2))) :=
          expect_mono hθ0.le hθ1 houter
      _ = Real.exp (-(θ * μ / 2)) := expect_const _ _
      _ ≤ Real.exp (-(θ * μ₀ / 2)) := by
          rw [Real.exp_le_exp]
          have h5 := mul_le_mul_of_nonneg_left hμ0 hθ0.le
          linarith
  -- Step VI: combine.
  have hsplit : ∀ ω : V → Bool,
      (if ∃ c ∈ R, ω c.j = true ∧ ∃ v ∈ c.τ, ω v = true then (0 : ℝ) else 1)
      ≤ (if Z ω < μ / 2 then (1 : ℝ) else 0)
        + (if (∀ v ∈ coveredSet R σ ω, ω v = false) ∧ μ / 2 ≤ Z ω
            then (1 : ℝ) else 0) := by
    intro ω
    by_cases hmiss : ∃ c ∈ R, ω c.j = true ∧ ∃ v ∈ c.τ, ω v = true
    · rw [if_pos hmiss]
      have h1 : (0 : ℝ) ≤ (if Z ω < μ / 2 then (1 : ℝ) else 0) := by positivity
      have h2 : (0 : ℝ) ≤ (if (∀ v ∈ coveredSet R σ ω, ω v = false) ∧ μ / 2 ≤ Z ω
          then (1 : ℝ) else 0) := by positivity
      linarith
    · rw [if_neg hmiss]
      have hallOff : ∀ v ∈ coveredSet R σ ω, ω v = false := by
        intro v hv
        obtain ⟨hoff, u, hu, huu⟩ := mem_coveredSet.mp hv
        obtain ⟨c, hcR, hvτ, hcj⟩ := mem_covSet.mp hu
        by_contra hvt
        simp only [Bool.not_eq_false] at hvt
        exact hmiss ⟨c, hcR, by rw [hcj]; exact huu, v, hvτ, hvt⟩
      by_cases hZb : Z ω < μ / 2
      · rw [if_pos hZb, if_neg (fun hcontra => (not_le.mpr hZb) hcontra.2)]
        norm_num
      · rw [if_neg hZb, if_pos ⟨hallOff, not_lt.mp hZb⟩]
        norm_num
  calc expect θ (fun ω : V → Bool =>
        if ∃ c ∈ R, ω c.j = true ∧ ∃ v ∈ c.τ, ω v = true then (0 : ℝ) else 1)
      ≤ expect θ (fun ω : V → Bool => (if Z ω < μ / 2 then (1 : ℝ) else 0)
          + (if (∀ v ∈ coveredSet R σ ω, ω v = false) ∧ μ / 2 ≤ Z ω
              then (1 : ℝ) else 0)) := expect_mono hθ0.le hθ1 hsplit
    _ = expect θ (fun ω => if Z ω < μ / 2 then (1 : ℝ) else 0)
        + expect θ (fun ω : V → Bool =>
            if (∀ v ∈ coveredSet R σ ω, ω v = false) ∧ μ / 2 ≤ Z ω
              then (1 : ℝ) else 0) := expect_add _ _ _
    _ ≤ 8 / μ₀ + Real.exp (-(θ * μ₀ / 2)) := add_le_add hcheb hcond
end NUS
