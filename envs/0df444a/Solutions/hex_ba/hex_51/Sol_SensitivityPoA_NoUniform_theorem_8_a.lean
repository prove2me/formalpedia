-- Prove2me | solution 1 for SensitivityPoA.NoUniform.theorem_8_a
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:28:12.172448+00:00
-- url     : https://prove2.me/submissions/d58ddaee-8680-4f2b-9666-24f04e389c7f

import Definitions.hex_6f.hex_cc.Def_KellyStochasticNetworks_Wardrop
import Definitions.hex_04.hex_29.Def_SensitivityPoA_NoUniform_Setting
import Mathlib
import Mathlib.Tactic

namespace SensitivityPoA.NoUniform

open KellyStochasticNetworks in
theorem unb (N : Network) (hN : N.Standing) (hA : N.Antichain)
    (d : Fin N.Sd → ℝ) (k₀ : Fin N.Sd) (hk₀ : 0 < d k₀) (hd : ∀ k, k ≠ k₀ → d k = 0)
    (B : ℝ) :
    ∃ Γ' ∈ gameSpace N, Γ'.d = d ∧ B < PoA Γ' ∧ ∀ j x, 0 ≤ x → x ≤ d k₀ → |Γ'.τ j x| ≤ (N.J : ℝ) + 1 := by
  classical
  obtain ⟨h01, hne, _, _, htwo⟩ := hN
  set D := d k₀ with hD
  set Sk := Finset.univ.filter fun r => N.s r = k₀ with hSk
  obtain ⟨r1, hr1, r2, hr2, h12⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two (htwo k₀))
  rw [Finset.mem_filter] at hr1 hr2
  have hA0 : ∀ j r, 0 ≤ N.A j r := fun j r => by rcases h01 j r with h | h <;> rw [h] <;> norm_num
  have hA1 : ∀ j r, N.A j r ≤ 1 := fun j r => by rcases h01 j r with h | h <;> rw [h] <;> norm_num
  have hdiff : ∀ r r', N.s r = N.s r' → r ≠ r' → ∃ j, N.A j r = 1 ∧ N.A j r' = 0 := by
    intro r r' hs hne'
    have := hA r r' hs hne'
    push Not at this
    obtain ⟨j, hj, hj'⟩ := this
    exact ⟨j, hj, (h01 j r').resolve_right hj'⟩
  obtain ⟨a0, ha01, ha02⟩ := hdiff r1 r2 (hr1.2.trans hr2.2.symm) h12
  set n : ℝ := (N.J : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; have : (0:ℝ) ≤ N.J := Nat.cast_nonneg _; linarith
  -- size of r1
  set m : ℝ := ∑ j, N.A j r1 with hm
  have hmn : m ≤ N.J := by
    rw [hm]
    refine le_trans (Finset.sum_le_sum (fun j _ => hA1 j r1)) ?_
    simp
  have hm1 : 1 ≤ m := by
    rw [hm]
    refine le_trans (le_of_eq ha01.symm) (Finset.single_le_sum (fun j _ => hA0 j r1) (Finset.mem_univ a0))
  set η : ℝ := 1 / (|B| + 1) with hη
  have hη0 : 0 < η := by rw [hη]; have := abs_nonneg B; positivity
  set J : ℝ := (N.J : ℝ) with hJ
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  set δ : ℝ := min (1/2) (η / (4 * (n * (J+1)))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by apply div_pos hη0; have : 0 < n := by linarith
                                               positivity)
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  set ε : ℝ := min 1 (η / (4 * (J+1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by apply div_pos hη0; positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show 0 < η / (4 * (J+1)) by apply div_pos hη0; positivity) (show 1 - δ < 1 by linarith)
  let base : Fin N.J → ℝ → ℝ := fun j x =>
    if N.A j r1 = 1 then (if N.A j r2 = 1 then ε else (x / D) ^ p) else n
  let Γ : Game N := ⟨base, d⟩
  have hT : totalDemand d = D := by
    unfold totalDemand
    rw [Finset.sum_eq_single k₀ (fun k _ h => hd k h) (fun h => absurd (Finset.mem_univ _) h)]
  have hb0 : ∀ j x, 0 ≤ x → 0 ≤ base j x := by
    intro j x hx
    simp only [base]
    split_ifs
    · exact hε0.le
    · exact pow_nonneg (div_nonneg hx hk₀.le) _
    · linarith
  have hbn : ∀ j x, 0 ≤ x → x ≤ D → base j x ≤ n := by
    intro j x hx hxD
    simp only [base]
    split_ifs
    · linarith
    · refine le_trans (pow_le_one₀ (div_nonneg hx hk₀.le) ?_) hn1
      rw [div_le_one hk₀]; exact hxD
    · exact le_rfl
  have hmem : Γ ∈ gameSpace N := by
    refine ⟨⟨fun j => ⟨?_, ?_, hb0 j⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.continuousOn
      show Continuous (fun x => base j x)
      simp only [base]
      split_ifs
      · exact continuous_const
      · exact (continuous_id.div_const D).pow p
      · exact continuous_const
    · intro x hx y _ hxy
      show base j x ≤ base j y
      simp only [base]
      split_ifs
      · exact le_rfl
      · exact pow_le_pow_left₀ (div_nonneg hx hk₀.le) (div_le_div_of_nonneg_right hxy hk₀.le) _
      · exact le_rfl
    · intro k
      by_cases h : k = k₀
      · rw [h]; exact hk₀.le
      · exact (hd k h).ge
    · show 0 < totalDemand d
      rw [hT]; exact hk₀
    · intro j x hx _
      show 0 < base j x
      simp only [base]
      split_ifs
      · exact hε0
      · exact pow_pos (div_pos hx hk₀) _
      · linarith
  -- facts about flows
  have hflow0 : ∀ f : Fin N.R → ℝ, f ∈ wardropFeasible N.s d → ∀ r, N.s r ≠ k₀ → f r = 0 := by
    intro f hf r hr
    have h := hf.2 (N.s r)
    rw [hd _ hr] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hf.1 r)).1 h r (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  have htot : ∀ f : Fin N.R → ℝ, f ∈ wardropFeasible N.s d → ∑ r, f r = D := by
    intro f hf
    have h := hf.2 k₀
    rw [← hD] at h
    rw [← h]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    refine hflow0 f hf r (fun e => hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩))
  have hy0 : ∀ f : Fin N.R → ℝ, (∀ r, 0 ≤ f r) → ∀ j, 0 ≤ linkFlow N.A f j := fun f hf j =>
    Finset.sum_nonneg (fun r _ => mul_nonneg (hA0 j r) (hf r))
  have hyD : ∀ f : Fin N.R → ℝ, f ∈ wardropFeasible N.s d → ∀ j, linkFlow N.A f j ≤ D := by
    intro f hf j
    rw [← htot f hf]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have := mul_le_mul_of_nonneg_right (hA1 j r) (hf.1 r)
    simpa using this
  have hyge : ∀ f : Fin N.R → ℝ, (∀ r, 0 ≤ f r) → ∀ j r, N.A j r = 1 → f r ≤ linkFlow N.A f j := by
    intro f hf j r h
    have := Finset.single_le_sum (f := fun r => N.A j r * f r) (fun r _ => mul_nonneg (hA0 j r) (hf r)) (Finset.mem_univ r)
    simp only [h, one_mul] at this
    exact this
  -- the flow concentrated on r1
  let f1 : Fin N.R → ℝ := fun r => if r = r1 then D else 0
  have hf1 : f1 ∈ wardropFeasible N.s d := by
    refine ⟨fun r => by simp only [f1]; split_ifs; exacts [hk₀.le, le_rfl], fun σ => ?_⟩
    simp only [f1]
    rw [Finset.sum_ite_eq']
    by_cases h : σ = k₀
    · rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact hr1.2⟩), h]
    · rw [if_neg, hd σ h]
      rw [Finset.mem_filter]; rintro ⟨_, e⟩; exact h (by rw [← e]; exact hr1.2)
  have hy1 : ∀ j, linkFlow N.A f1 j = N.A j r1 * D := by
    intro j
    unfold linkFlow
    simp only [f1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hroute1 : ∑ j, base j (linkFlow N.A f1 j) * N.A j r1 ≤ m := by
    rw [hm]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases h01 j r1 with h | h
    · rw [h, mul_zero]
    · rw [h, mul_one, hy1, h, one_mul]
      simp only [base, if_pos h, div_self hk₀.ne', one_pow]
      split_ifs
      · exact hε1
      · exact le_rfl
  have hWE : IsWE Γ f1 := by
    refine ⟨hf1, fun r r' hs hr => ?_⟩
    have hr1' : r = r1 := by
      by_contra h
      simp only [f1, if_neg h] at hr
      exact lt_irrefl _ hr
    subst hr1'
    show ∑ j, base j (linkFlow N.A f1 j) * N.A j r ≤ ∑ j, base j (linkFlow N.A f1 j) * N.A j r'
    by_cases h : r' = r
    · rw [h]
    obtain ⟨j, hj, hj'⟩ := hdiff r' r hs h
    have h1 : base j (linkFlow N.A f1 j) * N.A j r' = n := by
      rw [hj, mul_one]
      simp only [base, hj', zero_ne_one, if_false]
    have h2 : n ≤ ∑ j, base j (linkFlow N.A f1 j) * N.A j r' := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => base j (linkFlow N.A f1 j) * N.A j r')
        (fun i _ => mul_nonneg (hb0 i _ (hy0 f1 hf1.1 i)) (hA0 i r')) (Finset.mem_univ j)
    have : m ≤ n := by rw [hn]; linarith
    linarith [hroute1]
  have hcost1 : D * 1 ≤ cost Γ f1 := by
    unfold cost
    have h1 : linkFlow N.A f1 a0 * Γ.τ a0 (linkFlow N.A f1 a0) = D * 1 := by
      show linkFlow N.A f1 a0 * base a0 (linkFlow N.A f1 a0) = D * 1
      rw [hy1, ha01, one_mul]
      have : N.A a0 r2 ≠ 1 := by rw [ha02]; exact zero_ne_one
      simp only [base, if_pos ha01, if_neg this, div_self hk₀.ne', one_pow]
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => linkFlow N.A f1 j * Γ.τ j (linkFlow N.A f1 j))
      (fun i _ => mul_nonneg (hy0 f1 hf1.1 i) (hb0 i _ (hy0 f1 hf1.1 i))) (Finset.mem_univ a0)
  have hWEcost : D ≤ WECost Γ := by
    unfold WECost
    rw [mul_one] at hcost1
    refine le_trans hcost1 (le_csSup ?_ ⟨f1, hWE, rfl⟩)
    refine ⟨∑ _j : Fin N.J, D * n, ?_⟩
    rintro c ⟨f, hf, rfl⟩
    have hf' : f ∈ wardropFeasible N.s d := hf.1
    refine Finset.sum_le_sum (fun j _ => ?_)
    exact mul_le_mul (hyD f hf' j) (hbn j _ (hy0 f hf'.1 j) (hyD f hf' j)) (hb0 j _ (hy0 f hf'.1 j)) hk₀.le
  -- lower bound for every flow
  set low : ℝ := min (D/2) (D/2 * (1/2)^p) with hlow
  have hlow0 : 0 < low := by
    have : 0 < D/2 := by linarith
    exact lt_min this (mul_pos this (by positivity))
  have hlb : ∀ f : Fin N.R → ℝ, f ∈ wardropFeasible N.s d → low ≤ cost Γ f := by
    intro f hf
    set s := ∑ r ∈ Finset.univ.erase r1, f r with hs
    have hs1 : f r1 + s = D := by
      rw [hs, Finset.add_sum_erase _ _ (Finset.mem_univ r1)]; exact htot f hf
    have hterm : ∀ i, 0 ≤ linkFlow N.A f i * Γ.τ i (linkFlow N.A f i) := fun i =>
      mul_nonneg (hy0 f hf.1 i) (hb0 i _ (hy0 f hf.1 i))
    by_cases hbig : D/2 ≤ s
    · refine le_trans (min_le_left _ _) (le_trans hbig ?_)
      set Out := Finset.univ.filter (fun j => N.A j r1 ≠ 1) with hOut
      have h1 : s ≤ ∑ j ∈ Out, linkFlow N.A f j := by
        unfold linkFlow
        rw [Finset.sum_comm, hs]
        have h2 : ∀ r ∈ Finset.univ.erase r1, f r ≤ ∑ j ∈ Out, N.A j r * f r := by
          intro r hr
          by_cases hk : N.s r = k₀
          · obtain ⟨j, hj, hj'⟩ := hdiff r r1 (hk.trans hr1.2.symm) (Finset.mem_erase.1 hr).1
            have hjO : j ∈ Out := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj']; exact zero_ne_one⟩
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => N.A j r * f r) (fun i _ => mul_nonneg (hA0 i r) (hf.1 r)) hjO)
            simp only [hj, one_mul]
          · rw [hflow0 f hf r hk]
            simp
        refine le_trans (Finset.sum_le_sum h2) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun r _ _ => Finset.sum_nonneg (fun i _ => mul_nonneg (hA0 i r) (hf.1 r)))
      refine le_trans h1 ?_
      unfold cost
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => N.A j r1 ≠ 1) _) (fun i _ _ => hterm i))
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj' := (Finset.mem_filter.1 hj).2
      have : Γ.τ j (linkFlow N.A f j) = n := by
        show base j _ = n
        simp only [base, if_neg hj']
      rw [this]
      exact le_mul_of_one_le_right (hy0 f hf.1 j) hn1
    · push Not at hbig
      refine le_trans (min_le_right _ _) ?_
      have h1 : D/2 ≤ linkFlow N.A f a0 := le_trans (by linarith) (hyge f hf.1 a0 r1 ha01)
      have h2 : (1/2 : ℝ)^p ≤ Γ.τ a0 (linkFlow N.A f a0) := by
        show _ ≤ base a0 _
        have : N.A a0 r2 ≠ 1 := by rw [ha02]; exact zero_ne_one
        simp only [base, if_pos ha01, if_neg this]
        refine pow_le_pow_left₀ (by norm_num) ?_ _
        rw [le_div_iff₀ hk₀]; linarith
      refine le_trans (mul_le_mul h1 h2 (by positivity) (hy0 f hf.1 a0)) ?_
      exact Finset.single_le_sum (f := fun j => linkFlow N.A f j * Γ.τ j (linkFlow N.A f j))
        (fun i _ => hterm i) (Finset.mem_univ a0)
  -- a cheap flow
  let f2 : Fin N.R → ℝ := fun r => (if r = r1 then (1-δ) * D else 0) + (if r = r2 then δ * D else 0)
  have hf2 : f2 ∈ wardropFeasible N.s d := by
    refine ⟨fun r => ?_, fun σ => ?_⟩
    · simp only [f2]
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact mul_nonneg (by linarith) hk₀.le
        · exact le_rfl
      · split_ifs
        · exact mul_nonneg hδ0.le hk₀.le
        · exact le_rfl
    · simp only [f2]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases h : σ = k₀
      · rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact hr1.2⟩),
          if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact hr2.2⟩), h, ← hD]
        ring
      · rw [if_neg, if_neg, hd σ h, add_zero]
        · rw [Finset.mem_filter]; rintro ⟨_, e⟩; exact h (by rw [← e]; exact hr2.2)
        · rw [Finset.mem_filter]; rintro ⟨_, e⟩; exact h (by rw [← e]; exact hr1.2)
  have hy2 : ∀ j, linkFlow N.A f2 j = N.A j r1 * ((1-δ) * D) + N.A j r2 * (δ * D) := by
    intro j
    unfold linkFlow
    simp only [f2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hq : 0 < η / (4 * (J+1)) := by apply div_pos hη0; positivity
  have hcost2 : cost Γ f2 ≤ D * (η * (3/4)) := by
    unfold cost
    have hper : ∀ j, linkFlow N.A f2 j * Γ.τ j (linkFlow N.A f2 j) ≤ D * (3 * (η / (4 * (J+1)))) := by
      intro j
      show linkFlow N.A f2 j * base j (linkFlow N.A f2 j) ≤ _
      have hle := hyD f2 hf2 j
      have h0 := hy0 f2 hf2.1 j
      rcases h01 j r1 with h1 | h1
      · have hbj : base j (linkFlow N.A f2 j) = n := by
          simp only [base, h1, zero_ne_one, if_false]
        have hyj : linkFlow N.A f2 j ≤ δ * D := by
          rw [hy2, h1, zero_mul, zero_add]
          have := mul_le_mul_of_nonneg_right (hA1 j r2) (mul_nonneg hδ0.le hk₀.le)
          simpa using this
        rw [hbj]
        have h3 : δ * n ≤ η / (4 * (J+1)) := by
          have h4 : δ ≤ η / (4 * (n * (J+1))) := min_le_right _ _
          have hn0 : 0 < n := by linarith
          have := mul_le_mul_of_nonneg_right h4 hn0.le
          refine le_trans this (le_of_eq ?_)
          field_simp
        have h5 : linkFlow N.A f2 j * n ≤ δ * D * n := mul_le_mul_of_nonneg_right hyj (by linarith)
        have h6 := mul_le_mul_of_nonneg_left h3 hk₀.le
        have h7 : δ * D * n = D * (δ * n) := by ring
        have h8 := mul_nonneg hk₀.le hq.le
        linarith
      · have h8 := mul_nonneg hk₀.le hq.le
        rcases h01 j r2 with h2 | h2
        · have hne2 : N.A j r2 ≠ 1 := by rw [h2]; exact zero_ne_one
          have hyj : linkFlow N.A f2 j = (1-δ) * D := by
            rw [hy2, h1, h2]; ring
          have hbj : base j (linkFlow N.A f2 j) = (1-δ)^p := by
            simp only [base, if_pos h1, if_neg hne2, hyj]
            rw [mul_div_assoc, div_self hk₀.ne', mul_one]
          rw [hbj]
          have h5 : linkFlow N.A f2 j * (1-δ)^p ≤ D * (η / (4 * (J+1))) :=
            mul_le_mul hle hp.le (pow_nonneg (by linarith) _) hk₀.le
          linarith
        · have hbj : base j (linkFlow N.A f2 j) = ε := by
            simp only [base, if_pos h1, if_pos h2]
          rw [hbj]
          have h4 : ε ≤ η / (4 * (J+1)) := min_le_right _ _
          have h5 : linkFlow N.A f2 j * ε ≤ D * (η / (4 * (J+1))) := mul_le_mul hle h4 hε0.le hk₀.le
          linarith
    refine le_trans (Finset.sum_le_sum (fun j _ => hper j)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hJ]
    have : J * (D * (3 * (η / (4 * (J + 1))))) = D * (η * (3/4)) * (J / (J+1)) := by
      field_simp
    rw [this]
    refine mul_le_of_le_one_right (mul_nonneg hk₀.le (mul_nonneg hη0.le (by norm_num))) ?_
    rw [div_le_one (by positivity)]; linarith
  have hbdd : BddBelow (cost Γ '' {f | IsFlow Γ f}) := ⟨low, by
    rintro c ⟨f, hf, rfl⟩; exact hlb f hf⟩
  have hSOpos : 0 < SOCost Γ := by
    refine lt_of_lt_of_le hlow0 (le_csInf ⟨_, f2, hf2, rfl⟩ ?_)
    rintro c ⟨f, hf, rfl⟩; exact hlb f hf
  have hSOle : SOCost Γ ≤ D * (η * (3/4)) := le_trans (csInf_le hbdd ⟨f2, hf2, rfl⟩) hcost2
  refine ⟨Γ, hmem, rfl, ?_, ?_⟩
  · unfold PoA
    rw [lt_div_iff₀ hSOpos]
    have h1 : |B| * SOCost Γ ≤ |B| * (D * (η * (3/4))) := mul_le_mul_of_nonneg_left hSOle (abs_nonneg _)
    have h2 : |B| * η < 1 := by
      rw [hη, mul_one_div, div_lt_one (by positivity)]; linarith
    have h3 : B * SOCost Γ ≤ |B| * SOCost Γ := mul_le_mul_of_nonneg_right (le_abs_self _) hSOpos.le
    have h4 : |B| * (D * (η * (3/4))) < D := by
      have : |B| * (D * (η * (3/4))) = D * ((|B| * η) * (3/4)) := by ring
      rw [this]
      exact mul_lt_of_lt_one_right hk₀ (by linarith)
    linarith
  · intro j x hx hxD
    show |base j x| ≤ _
    rw [abs_of_nonneg (hb0 j x hx)]
    exact hbn j x hx hxD

open KellyStochasticNetworks Pointwise in
theorem scale_inv (N : Network) (Γ : Game N) (u : ℝ) (hu : 0 < u) :
    PoA (costNormalize u Γ) = PoA Γ ∧ (Γ ∈ gameSpace N → costNormalize u Γ ∈ gameSpace N) := by
  classical
  constructor
  · have hcost : cost (costNormalize u Γ) = fun f => u⁻¹ • cost Γ f := by
      funext f
      unfold cost costNormalize
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by simp only; ring)
    have hWE : {f | IsWE (costNormalize u Γ) f} = {f | IsWE Γ f} := by
      ext f
      show IsWE (costNormalize u Γ) f ↔ IsWE Γ f
      unfold IsWE IsWardropEquilibrium costNormalize
      refine and_congr_right (fun _ => ?_)
      refine forall_congr' (fun r => forall_congr' (fun r' => imp_congr_right (fun _ => imp_congr_right (fun _ => ?_))))
      have e : ∀ s : Fin N.R, ∑ j, Γ.τ j (linkFlow N.A f j) / u * N.A j s
          = (∑ j, Γ.τ j (linkFlow N.A f j) * N.A j s) / u := by
        intro s
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [e]
      exact div_le_div_iff_of_pos_right hu
    have hF : {f | IsFlow (costNormalize u Γ) f} = {f | IsFlow Γ f} := rfl
    have himg : ∀ S : Set (Fin N.R → ℝ), (fun f => u⁻¹ • cost Γ f) '' S = u⁻¹ • (cost Γ '' S) := by
      intro S
      rw [← Set.image_smul, Set.image_image]
    unfold PoA WECost SOCost
    rw [hWE, hF, hcost, himg, himg, Real.sSup_smul_of_nonneg (inv_nonneg.2 hu.le), Real.sInf_smul_of_nonneg (inv_nonneg.2 hu.le), smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hu.ne')]
  · rintro ⟨⟨hc, hd⟩, hT, hpos⟩
    refine ⟨⟨fun j => ?_, hd⟩, hT, fun j x hx hxT => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hc j
      refine ⟨h1.div_const u, fun a ha b hb hab => ?_, fun x hx => div_nonneg (h3 x hx) hu.le⟩
      exact div_le_div_of_nonneg_right (h2 ha hb hab) hu.le
    · exact div_pos (hpos j x hx hxT) hu

theorem _root_.solution (N : Network) (hN : N.Standing) (hA : N.Antichain) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ Γ ∈ gameSpace N, ∀ Γ' ∈ gameSpace N,
        |PoA Γ - PoA Γ'| ≤ κ * gameDist Γ Γ' ^ γ  := by
  rintro ⟨γ, hγ, κ, hκ, hH⟩
  obtain ⟨k₀⟩ : Nonempty (Fin N.Sd) := ⟨⟨0, hN.2.2.1⟩⟩
  set d : Fin N.Sd → ℝ := Pi.single k₀ 1 with hd
  have hk : 0 < d k₀ := by rw [hd, Pi.single_eq_same]; exact one_pos
  have hk1 : d k₀ = 1 := by rw [hd, Pi.single_eq_same]
  have h0 : ∀ k, k ≠ k₀ → d k = 0 := fun k h => by rw [hd, Pi.single_eq_of_ne h]
  have hT : totalDemand d = 1 := by
    unfold totalDemand
    rw [Finset.sum_eq_single k₀ (fun k _ h => h0 k h) (fun h => absurd (Finset.mem_univ _) h), hk1]
  obtain ⟨Γ1, m1, d1, _, b1⟩ := unb N hN hA d k₀ hk h0 0
  obtain ⟨Γ2, m2, d2, h2, b2⟩ := unb N hN hA d k₀ hk h0 (PoA Γ1)
  rw [hk1] at b1 b2
  set Δ := PoA Γ2 - PoA Γ1 with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  set C : ℝ := 2 * ((N.J : ℝ) + 1) with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  set t : ℝ := (Δ / (2 * κ)) ^ γ⁻¹ with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (div_pos hΔ0 (by linarith)) _
  set u : ℝ := C / t with hu
  have hu0 : 0 < u := div_pos hC0 ht0
  have hCu : C / u = t := by rw [hu]; field_simp
  have key := hH _ ((scale_inv N Γ1 u hu0).2 m1) _ ((scale_inv N Γ2 u hu0).2 m2)
  rw [(scale_inv N Γ1 u hu0).1, (scale_inv N Γ2 u hu0).1] at key
  have hdist : gameDist (costNormalize u Γ1) (costNormalize u Γ2) ≤ t := by
    have hbound : ∀ j x, 0 ≤ x → x ≤ 1 → |Γ1.τ j x / u - Γ2.τ j x / u| ≤ t := by
      intro j x hx hx1
      rw [div_sub_div_same, abs_div, abs_of_pos hu0, ← hCu]
      refine div_le_div_of_nonneg_right ?_ hu0.le
      refine le_trans (abs_sub _ _) ?_
      have e1 := b1 j x hx hx1
      have e2 := b2 j x hx hx1
      rw [hC]; linarith
    unfold gameDist
    have e1 : (costNormalize u Γ1).d = d := d1
    have e2 : (costNormalize u Γ2).d = d := d2
    rw [e1, e2, sub_self, norm_zero]
    refine max_le ht0.le (max_le ?_ ?_)
    · refine Real.sSup_le ?_ ht0.le
      rintro y ⟨⟨j, x⟩, ⟨_, hx⟩, rfl⟩
      rw [hT, min_self] at hx
      exact hbound j x hx.1 hx.2
    · rw [pi_norm_le_iff_of_nonneg ht0.le]
      intro j
      rw [Real.norm_eq_abs, hT]
      exact hbound j 1 zero_le_one le_rfl
  have hdn : 0 ≤ gameDist (costNormalize u Γ1) (costNormalize u Γ2) := by
    unfold gameDist
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have h3 : gameDist (costNormalize u Γ1) (costNormalize u Γ2) ^ γ ≤ Δ / (2 * κ) := by
    refine le_trans (Real.rpow_le_rpow hdn hdist hγ.le) (le_of_eq ?_)
    rw [ht, Real.rpow_inv_rpow (div_nonneg hΔ0.le (by linarith)) hγ.ne']
  have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
  have h5 : κ * (Δ / (2 * κ)) = Δ / 2 := by field_simp
  rw [abs_sub_comm, abs_of_pos (by rw [← hΔ]; exact hΔ0), ← hΔ] at key
  linarith


end SensitivityPoA.NoUniform

