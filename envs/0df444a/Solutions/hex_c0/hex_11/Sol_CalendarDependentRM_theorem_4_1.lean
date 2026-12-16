-- Prove2me | solution 1 for CalendarDependentRM.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T17:41:19.241691+00:00
-- url     : https://prove2.me/submissions/cae9f9e7-48bc-49b0-b3c1-9a521c83dc25

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun
import Theorems.hex_63.hex_03.Thm_CalendarDependentRM_theorem_3_1
import Theorems.hex_cf.hex_cb.Thm_CalendarDependentRM_display_3
import Theorems.hex_cc.hex_57.Thm_CalendarDependentRM_display_4
import Theorems.hex_54.hex_7a.Thm_CalendarDependentRM_section_I
import Theorems.hex_54.hex_fb.Thm_CalendarDependentRM_lemma_5_3

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace Theorem41Aux

variable {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)

lemma prob_nonneg (E : (Fin K → Fin T) → Prop) : 0 ≤ I.chain.prob E :=
  Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact Finset.prod_nonneg fun r _ => I.chain.trans_nonneg r _ _
    · exact le_rfl

lemma zero_feasible : I.Feasible (fun _ _ _ _ => (0 : ℝ)) := {
  nonneg := fun _ _ _ _ => le_rfl
  capacity := fun i _ _ _ => by simp
  le_lam := fun k j t _ => I.lam_nonneg k t j
}

lemma objective_nonneg_of_isOptimal {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.IsOptimal x) :
    0 ≤ I.objective x := by
  have h0 : I.objective (fun _ _ _ _ => (0 : ℝ)) = 0 := by
    unfold Instance.objective; simp
  rw [← h0]
  exact hx.2 _ (zero_feasible I)

lemma neg_revenue_zero_of_isOptimal {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.IsOptimal x)
    (k : Fin K) (j : J) (t q : Fin T)
    (hpos : 0 < I.chain.prob (I.chain.reach k t q)) (hf : I.f j < 0) :
    x k j t q = 0 := by
  let x' : Fin K → J → Fin T → Fin T → ℝ :=
    fun k' j' t' q' => if k' = k ∧ j' = j ∧ t' = t ∧ q' = q then 0 else x k' j' t' q'
  have hx'_le : ∀ k' j' t' q', x' k' j' t' q' ≤ x k' j' t' q' := fun k' j' t' q' => by
    simp only [x']
    split_ifs
    · exact hx.1.nonneg k' j' t' q'
    · exact le_rfl
  have hx'_feas : I.Feasible x' := {
    nonneg := fun k' j' t' q' => by
      simp only [x']; split_ifs <;> [exact le_rfl; exact hx.1.nonneg k' j' t' q']
    le_lam := fun k' j' t' q' => le_trans (hx'_le k' j' t' q') (hx.1.le_lam k' j' t' q')
    capacity := fun i k' t' q' => by
      refine le_trans (add_le_add ?_ ?_) (hx.1.capacity i k' t' q')
      · refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j' _ => ?_
        refine mul_le_mul_of_nonneg_left (hx'_le ℓ j' s p) ?_
        exact mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (prob_nonneg I _) (prob_nonneg I _))
      · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j' _ =>
          mul_le_mul_of_nonneg_left (hx'_le k' j' s q') (Nat.cast_nonneg _)
  }
  have hdiff : I.objective x - I.objective x' =
      I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q := by
    unfold Instance.objective
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [x']
          · intro j' _ hj'; simp [x', hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q' _ hq'
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', hq']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t' _ ht'
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun q' _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', ht']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun t' _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun q' _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : I.objective x' ≤ I.objective x := hx.2 x' hx'_feas
  have hnn : 0 ≤ I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q := by linarith
  have hx_nn := hx.1.nonneg k j t q
  by_contra hne
  have hx_pos : 0 < x k j t q := lt_of_le_of_ne hx_nn (Ne.symm hne)
  have hneg : I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf hpos) hx_pos
  linarith

end Theorem41Aux

theorem solution {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {K T : ℕ} [NeZero K] (I : Instance R J K T)
    (hc : ∀ i, 1 ≤ I.c i) (hL : 1 ≤ I.L) {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε) :
    (∃ x, I.IsOptimal x) ∧
      ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∀ x, I.IsOptimal x →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (run : PolicyRun I γ x P),
          I.OPT ≤ I.objective x ∧
          I.bound ε * I.objective x ≤ run.APX ∧
          (0 < I.OPT → I.bound ε ≤ run.APX / I.objective x ∧
            run.APX / I.objective x ≤ run.APX / I.OPT) := by
  have h31 := CalendarDependentRM.theorem_3_1 I
  refine ⟨h31.1, ?_⟩
  let B₁ : ℝ := 1 / (4 * I.L)
  let B₂ : ℝ := 1 - 4 * Real.sqrt ((I.cmin + (1 / ε ^ 6) * ((K : ℝ) - 1)) * Real.log I.cmin) / I.cmin -
    I.L / I.cmin
  have hbound : I.bound ε = max B₁ B₂ := rfl
  by_cases hB : B₂ ≤ B₁
  · -- First branch: constant-factor guarantee 1/(4L) via Section I
    have hbe : I.bound ε = 1 / (4 * I.L) := by rw [hbound, max_eq_left hB]
    refine ⟨1 / (2 * I.L), ?_, ?_⟩
    · constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith
    · intro x hx Ω _ P _ run
      rw [hbe]
      have hsec := (CalendarDependentRM.section_I hc hε hmin hx run).2.2 hL rfl
      exact ⟨h31.2 x hx, hsec.1, hsec.2⟩
  · -- Second branch: asymptotic guarantee via Lemma 5.3
    push Not at hB
    have hbe : I.bound ε = B₂ := by rw [hbound, max_eq_right (le_of_lt hB)]
    have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
    have hB₂_pos : 0 < B₂ := lt_trans hB₁_pos hB
    have hcmin_ge_one : (1 : ℝ) ≤ I.cmin := by
      unfold Instance.cmin
      exact_mod_cast Finset.le_inf' Finset.univ_nonempty I.c (fun i _ => hc i)
    have hcmin_pos : 0 < I.cmin := by linarith
    have hcmin_le : ∀ i : R, I.cmin ≤ (I.c i : ℝ) := fun i => by
      unfold Instance.cmin
      exact_mod_cast Finset.inf'_le I.c (Finset.mem_univ i)
    have hlog_nn : 0 ≤ Real.log I.cmin := Real.log_nonneg hcmin_ge_one
    have hK_ge1 : (1 : ℕ) ≤ K := Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
    have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      linarith
    set δ : ℝ := 1 / ε ^ 6
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    set M : ℝ := 3 * δ * ((K : ℝ) - 1)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    -- Compare sqrt(4(cmin + 3δ(K-1)) log cmin) with 4 sqrt((cmin + δ(K-1)) log cmin)
    have hsqrt_le :
        Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) ≤
          4 * Real.sqrt ((I.cmin + δ * ((K : ℝ) - 1)) * Real.log I.cmin) := by
      have h16 : Real.sqrt (16 * ((I.cmin + δ * ((K : ℝ) - 1)) * Real.log I.cmin)) =
          4 * Real.sqrt ((I.cmin + δ * ((K : ℝ) - 1)) * Real.log I.cmin) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        have h4 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [← h16]
      refine Real.sqrt_le_sqrt ?_
      have hinner : 4 * (I.cmin + M) ≤ 16 * (I.cmin + δ * ((K : ℝ) - 1)) := by
        dsimp [M]; nlinarith
      nlinarith
    set γ : ℝ := 1 - Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) / I.cmin
    have hfrac_nn : 0 ≤ Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) / I.cmin := by
      positivity
    have hfrac_le : Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) / I.cmin ≤
        4 * Real.sqrt ((I.cmin + δ * ((K : ℝ) - 1)) * Real.log I.cmin) / I.cmin :=
      div_le_div_of_nonneg_right hsqrt_le (le_of_lt hcmin_pos)
    have hL_div_pos : 0 < I.L / I.cmin := div_pos (by linarith) hcmin_pos
    have hfrac_lt1 : Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) / I.cmin < 1 := by
      dsimp [B₂] at hB₂_pos
      linarith
    have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    refine ⟨γ, hγ_mem, ?_⟩
    intro x hx Ω _ P _ run
    -- Step 1: Bound overBudget probability by 1 / cmin via Lemma 5.3
    have hover_le : ∀ (i : R) (k : Fin K) (t q : Fin T),
        (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤
          1 / I.cmin := by
      intro i k t q
      have hci_pos : 0 < (I.c i : ℝ) := lt_of_lt_of_le hcmin_pos (hcmin_le i)
      have hden_pos : 0 < (I.c i : ℝ) + M := by linarith
      set lamb : ℝ := (1 - γ) * (I.c i : ℝ) / (2 * ((I.c i : ℝ) + M))
      have hlamb_mem : lamb ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · dsimp [lamb]
          have : 0 ≤ 1 - γ := by linarith [hγ_mem.2]
          positivity
        · dsimp [lamb]
          rw [div_le_one (by linarith)]
          have h1γ : 1 - γ ≤ 1 := by linarith [hγ_mem.1]
          nlinarith
      have h53 := CalendarDependentRM.lemma_5_3 hε hmin hx.1 run k i t q hlamb_mem
      have hk_le : ((k : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by
        have hklt : (k : ℕ) + 1 ≤ K := k.isLt
        have : ((k : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hklt
        linarith
      have hexp1 : ((I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ)) * lamb ^ 2 -
            (1 - γ) * (I.c i : ℝ) * lamb ≤
          ((I.c i : ℝ) + M) * lamb ^ 2 - (1 - γ) * (I.c i : ℝ) * lamb := by
        have h3k : (3 / ε ^ 6) * ((k : ℕ) : ℝ) ≤ M := by
          dsimp [M, δ]
          have hrew : 3 / ε ^ 6 = 3 * (1 / ε ^ 6) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hk_le (by positivity)
        have hl2 : 0 ≤ lamb ^ 2 := sq_nonneg lamb
        nlinarith
      have hexp2 : ((I.c i : ℝ) + M) * lamb ^ 2 - (1 - γ) * (I.c i : ℝ) * lamb =
          -((1 - γ) * (I.c i : ℝ)) ^ 2 / (4 * ((I.c i : ℝ) + M)) := by
        dsimp [lamb]
        field_simp [ne_of_gt hden_pos]
        ring
      have hexp3 : -((1 - γ) * (I.c i : ℝ)) ^ 2 / (4 * ((I.c i : ℝ) + M)) ≤
          -((1 - γ) * I.cmin) ^ 2 / (4 * (I.cmin + M)) := by
        have hcminM_pos : 0 < I.cmin + M := by linarith
        rw [neg_div, neg_div, neg_le_neg_iff]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hci_ge := hcmin_le i
        have hdiff : 0 ≤ ((I.c i : ℝ) - I.cmin) * ((I.c i : ℝ) * I.cmin + ((I.c i : ℝ) + I.cmin) * M) :=
          mul_nonneg (by linarith) (by positivity)
        have hstep : I.cmin ^ 2 * ((I.c i : ℝ) + M) ≤ (I.c i : ℝ) ^ 2 * (I.cmin + M) := by
          linarith
        have h1γ2 : 0 ≤ (1 - γ) ^ 2 := sq_nonneg (1 - γ)
        have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h1γ2)
        linarith
      have hexp4 : -((1 - γ) * I.cmin) ^ 2 / (4 * (I.cmin + M)) = -Real.log I.cmin := by
        have h1γc : (1 - γ) * I.cmin = Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) := by
          dsimp [γ]
          field_simp [ne_of_gt hcmin_pos]
          ring
        rw [h1γc, Real.sq_sqrt (by positivity)]
        have hcminM_pos : 0 < I.cmin + M := by linarith
        field_simp [ne_of_gt hcminM_pos]
      calc (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q)
          ≤ Real.exp (((I.c i : ℝ) + (3 / ε ^ 6) * ((k : ℕ) : ℝ)) * lamb ^ 2 -
              (1 - γ) * (I.c i : ℝ) * lamb) := h53
        _ ≤ Real.exp (-Real.log I.cmin) :=
            Real.exp_le_exp.mpr (by linarith [hexp1, hexp2, hexp3, hexp4])
        _ = 1 / I.cmin := by
            rw [Real.exp_neg, Real.exp_log hcmin_pos, one_div]
    -- Step 2: Combine with Display (3) and Display (4) to get APX ≥ γ (1 - L / cmin) Z_LP
    have hAPX_ge : γ * (1 - I.L / I.cmin) * I.objective x ≤ run.APX := by
      rw [CalendarDependentRM.display_3 hx.1 run]
      unfold Instance.objective
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hpos : 0 < I.chain.prob (I.chain.reach k t q)
      · by_cases hf : 0 ≤ I.f j
        · have hd4 := CalendarDependentRM.display_4 run k t q j hpos
          have hG_ge : 1 - I.L / I.cmin ≤
              (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} := by
            have hsum_le : ∑ i ∈ I.A j,
                (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤
                I.L / I.cmin := by
              calc ∑ i ∈ I.A j,
                    (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q)
                  ≤ ∑ _i ∈ I.A j, (1 / I.cmin) := Finset.sum_le_sum fun i _ => hover_le i k t q
                _ = ((I.A j).card : ℝ) * (1 / I.cmin) := by simp
                _ ≤ I.L * (1 / I.cmin) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    unfold Instance.L
                    exact_mod_cast Finset.le_sup (f := fun j' => (I.A j').card) (Finset.mem_univ j)
                _ = I.L / I.cmin := by ring
            linarith [hd4.1, hd4.2.1, hd4.2.2.1, hd4.2.2.2]
          have hcoef_nn : 0 ≤ I.f j * I.chain.prob (I.chain.reach k t q) * (γ * x k j t q) :=
            mul_nonneg (mul_nonneg hf (le_of_lt hpos))
              (mul_nonneg hγ_mem.1 (hx.1.nonneg k j t q))
          have hmul := mul_le_mul_of_nonneg_left hG_ge hcoef_nn
          linarith
        · push Not at hf
          have hx0 := Theorem41Aux.neg_revenue_zero_of_isOptimal I hx k j t q hpos hf
          simp [hx0]
      · have hp0 : I.chain.prob (I.chain.reach k t q) = 0 :=
          le_antisymm (not_lt.mp hpos) (Theorem41Aux.prob_nonneg I _)
        simp [hp0]
    -- Step 3: Compare B₂ with γ * (1 - L / cmin)
    have hB₂_le : B₂ ≤ γ * (1 - I.L / I.cmin) := by
      have hprod : 0 ≤ (1 - γ) * (I.L / I.cmin) :=
        mul_nonneg (by linarith [hγ_mem.2]) (le_of_lt hL_div_pos)
      have h1 : γ - I.L / I.cmin ≤ γ * (1 - I.L / I.cmin) := by linarith
      have h2 : B₂ ≤ γ - I.L / I.cmin := by
        have hB2_def : B₂ = 1 - 4 * Real.sqrt ((I.cmin + δ * ((K : ℝ) - 1)) * Real.log I.cmin) / I.cmin -
            I.L / I.cmin := rfl
        have hγ_def : γ = 1 - Real.sqrt (4 * (I.cmin + M) * Real.log I.cmin) / I.cmin := rfl
        rw [hB2_def, hγ_def]
        linarith [hfrac_le]
      exact le_trans h2 h1
    have hobj_nn : 0 ≤ I.objective x := Theorem41Aux.objective_nonneg_of_isOptimal I hx
    have hmain : I.bound ε * I.objective x ≤ run.APX := by
      rw [hbe]
      exact le_trans (mul_le_mul_of_nonneg_right hB₂_le hobj_nn) hAPX_ge
    refine ⟨h31.2 x hx, hmain, fun hOPT => ?_⟩
    have hOPT_le : I.OPT ≤ I.objective x := h31.2 x hx
    have hobj_pos : 0 < I.objective x := lt_of_lt_of_le hOPT hOPT_le
    have hratio1 : I.bound ε ≤ run.APX / I.objective x := (le_div_iff₀ hobj_pos).mpr hmain
    have hAPX_nn : 0 ≤ run.APX := by
      have hb_nn : 0 ≤ I.bound ε := by rw [hbe]; exact le_of_lt hB₂_pos
      exact le_trans (mul_nonneg hb_nn (le_of_lt hobj_pos)) hmain
    have hratio2 : run.APX / I.objective x ≤ run.APX / I.OPT :=
      div_le_div_of_nonneg_left hAPX_nn hOPT hOPT_le
    exact ⟨hratio1, hratio2⟩
