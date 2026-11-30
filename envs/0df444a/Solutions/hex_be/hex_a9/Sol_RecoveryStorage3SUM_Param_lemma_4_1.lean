-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:31.230091+00:00
-- url     : https://prove2.me/submissions/aa1fc9e7-b700-45d1-a3a9-d94a1217e288

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RS3_PA_lemma_4_1
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param

/-- `C(m, s) (m+w)^s ≤ C(m+w, s) m^s`. -/
lemma choose_mul_pow_le (m w : ℕ) : ∀ s : ℕ,
    ((m.choose s : ℝ) * ((m + w : ℕ) : ℝ) ^ s ≤ ((m + w).choose s : ℝ) * (m : ℝ) ^ s)
  | 0 => by simp
  | s + 1 => by
    have IH := choose_mul_pow_le m w s
    by_cases hs : s + 1 ≤ m
    · have h1 : ((m.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          (m.choose s : ℝ) * ((m : ℝ) - s) := by
        have := Nat.choose_succ_right_eq m s
        have h' : ((m.choose (s+1) * (s+1) : ℕ) : ℝ) = ((m.choose s * (m - s) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub (by omega : s ≤ m)] at h'
        push_cast
        linarith
      have h2 : (((m + w).choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((m + w).choose s : ℝ) * (((m + w : ℕ) : ℝ) - s) := by
        have := Nat.choose_succ_right_eq (m + w) s
        have h' : (((m + w).choose (s+1) * (s+1) : ℕ) : ℝ) =
            (((m + w).choose s * (m + w - s) : ℕ) : ℝ) := by rw [this]
        push_cast [Nat.cast_sub (by omega : s ≤ m + w)] at h'
        push_cast
        linarith
      have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      have hm : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
      have hmw : ((m + w : ℕ) : ℝ) = (m : ℝ) + w := by push_cast; ring
      rw [← mul_le_mul_iff_left₀ hspos]
      calc (m.choose (s + 1) : ℝ) * ((m + w : ℕ) : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ)
          = ((m.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * ((m + w : ℕ) : ℝ) ^ (s + 1) := by
            ring
        _ = (m.choose s : ℝ) * ((m : ℝ) - s) * ((m + w : ℕ) : ℝ) ^ (s + 1) := by rw [h1]
        _ = ((m.choose s : ℝ) * ((m + w : ℕ) : ℝ) ^ s) * (((m : ℝ) - s) * ((m + w : ℕ) : ℝ)) := by
            ring
        _ ≤ (((m + w).choose s : ℝ) * (m : ℝ) ^ s) * (((m : ℝ) - s) * ((m + w : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right IH
            apply mul_nonneg (by linarith) (by positivity)
        _ ≤ (((m + w).choose s : ℝ) * (m : ℝ) ^ s) * ((((m + w : ℕ) : ℝ) - s) * m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hmw]
            have : (0 : ℝ) ≤ s * w := by positivity
            nlinarith
        _ = (((m + w).choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * (m : ℝ) ^ (s + 1) := by
            rw [h2]; ring
        _ = ((m + w).choose (s + 1) : ℝ) * (m : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) := by ring
    · have : m.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity

/-- `C(n-w, s) ≤ C(n, s) exp(-w s / n)`. -/
lemma choose_avoid (n w s : ℕ) (hw : w ≤ n) (hn : 0 < n) :
    (((n - w).choose s : ℕ) : ℝ) ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) := by
  have h := choose_mul_pow_le (n - w) w s
  rw [show n - w + w = n by omega] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnw : ((n - w : ℕ) : ℝ) = n - w := by push_cast [Nat.cast_sub hw]; ring
  rw [hnw] at h
  have hratio : (((n:ℝ) - w) / n) ^ s ≤ Real.exp (-(w : ℝ) * s / n) := by
    have hb : ((n:ℝ) - w) / n ≤ Real.exp (-(w:ℝ) / n) := by
      have := Real.add_one_le_exp (-(w:ℝ) / n)
      have e : ((n:ℝ) - w) / n = -(w:ℝ)/n + 1 := by field_simp; ring
      rw [e]; exact this
    have h0 : 0 ≤ ((n:ℝ) - w) / n := by
      apply div_nonneg _ hn'.le
      have : (w:ℝ) ≤ n := by exact_mod_cast hw
      linarith
    calc (((n:ℝ) - w) / n) ^ s ≤ (Real.exp (-(w:ℝ) / n)) ^ s := pow_le_pow_left₀ h0 hb s
      _ = Real.exp (-(w : ℝ) * s / n) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow : (0 : ℝ) < (n : ℝ) ^ s := by positivity
  calc (((n - w).choose s : ℕ) : ℝ) = (((n - w).choose s : ℕ) : ℝ) * (n:ℝ) ^ s / (n:ℝ) ^ s := by
        field_simp
    _ ≤ (n.choose s : ℝ) * ((n:ℝ) - w) ^ s / (n:ℝ) ^ s := by
        apply div_le_div_of_nonneg_right h hpow.le
    _ = (n.choose s : ℝ) * ((((n:ℝ) - w) / n) ^ s) := by rw [div_pow]; ring
    _ ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)

theorem main (A B : Finset ℤ) (τ s : ℕ) (hB : B.card = A.card) (hτ : 1 ≤ τ) (hs : s ≤ A.card) :
    unifProb (sampleSpaceP A s) (fun R => ¬ HeavyCoveredP A B R τ) ≤
      (A.card : ℝ) ^ 2 * Real.exp (-((τ : ℝ) * s / (A.card : ℝ))) := by
  classical
  have hU : unifProb (sampleSpaceP A s) (fun R => ¬ HeavyCoveredP A B R τ) =
      (((sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ)).card : ℝ) /
        ((sampleSpaceP A s).card : ℝ) := by
    unfold unifProb
    congr 2
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [hU]
  set n := A.card with hndef
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have hA : A = ∅ := Finset.card_eq_zero.mp hn0
    have hfil : (sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro R _ hR
      apply hR
      intro c hc
      exfalso
      have := hc.1
      unfold countIn at this
      rw [hA] at this
      simp at this
    rw [hfil]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  set S := (A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2) with hSdef
  set Hv := S.filter (fun c => IsHeavyP A B τ c) with hHv
  set Wc : ℤ → Finset ℤ := fun c => A.filter (fun a => c - a ∉ B) with hWc
  have hsub : (sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ) ⊆
      Hv.biUnion (fun c => (Wc c).powersetCard s) := by
    intro R hR
    simp only [Finset.mem_filter, sampleSpaceP, Finset.mem_powersetCard] at hR
    obtain ⟨⟨hRA, hRs⟩, hnot⟩ := hR
    unfold HeavyCoveredP at hnot
    push Not at hnot
    obtain ⟨c, hc, hcm⟩ := hnot
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    refine ⟨c, ?_, ?_, hRs⟩
    · simp only [hHv, Finset.mem_filter, hSdef, Finset.mem_image]
      refine ⟨?_, hc⟩
      have := hc.1
      unfold countIn at this
      obtain ⟨x, hx⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter] at hx
      exact ⟨x, hx.1, hx.2⟩
    · intro a ha
      simp only [hWc, Finset.mem_filter]
      refine ⟨hRA ha, fun hb => hcm ?_⟩
      unfold markedSet
      simp only [Finset.mem_image, Finset.mem_product]
      exact ⟨(a, c - a), ⟨ha, hb⟩, by ring⟩
  have hterm : ∀ c ∈ Hv, (((Wc c).powersetCard s).card : ℝ) ≤
      (n.choose s : ℝ) * Real.exp (-((τ : ℝ) * s / (n : ℝ))) := by
    intro c hc
    simp only [hHv, Finset.mem_filter] at hc
    obtain ⟨_, _, hheavy⟩ := hc
    rw [Finset.card_powersetCard]
    set w := countIn A B c
    have hwA : w ≤ (A.filter fun a => c - a ∈ B).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℤ × ℤ => x.1)
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_product] at hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨hx.1.1, ?_⟩
        have : c - x.1 = x.2 := by rw [← hx.2]; ring
        rw [this]; exact hx.1.2
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_product] at hx hy
        simp only at hxy
        ext
        · exact hxy
        · have := hx.2; have := hy.2; omega
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun a => c - a ∈ B)
    have hWcard : (Wc c).card ≤ n - w := by
      simp only [hWc]; omega
    have hwn : w ≤ n := by omega
    calc (((Wc c).card.choose s : ℕ) : ℝ) ≤ (((n - w).choose s : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose s hWcard
      _ ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) := choose_avoid n w s hwn hnpos
      _ ≤ (n.choose s : ℝ) * Real.exp (-((τ : ℝ) * s / (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hwτ : (τ : ℝ) ≤ w := by exact_mod_cast hheavy
          have h1 : (τ : ℝ) * s / n ≤ (w : ℝ) * s / n := by
            apply div_le_div_of_nonneg_right _ hn'.le
            exact mul_le_mul_of_nonneg_right hwτ (by positivity)
          have e2 : -(w : ℝ) * s / n = -((w : ℝ) * s / n) := by ring
          rw [e2]; linarith
  have hHv_card : (Hv.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : Hv.card ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ (A ×ˢ B).card := Finset.card_image_le
    rw [Finset.card_product, hB] at h2
    have : Hv.card ≤ n ^ 2 := by rw [sq]; exact h1.trans (h2.trans (le_of_eq rfl))
    exact_mod_cast this
  have hchoose : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  set E := Real.exp (-((τ : ℝ) * s / (n : ℝ))) with hE
  have hcard : (((sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ)).card : ℝ) ≤
      (n : ℝ) ^ 2 * ((n.choose s : ℝ) * E) := by
    calc (((sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ)).card : ℝ)
        ≤ ((Hv.biUnion (fun c => (Wc c).powersetCard s)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Hv, (((Wc c).powersetCard s).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ c ∈ Hv, (n.choose s : ℝ) * E :=
          Finset.sum_le_sum hterm
      _ = Hv.card * ((n.choose s : ℝ) * E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((n.choose s : ℝ) * E) :=
          mul_le_mul_of_nonneg_right hHv_card (by positivity)
  have hss : ((sampleSpaceP A s).card : ℝ) = n.choose s := by
    simp only [sampleSpaceP, Finset.card_powersetCard]; rfl
  rw [hss, div_le_iff₀ hchoose]
  calc (((sampleSpaceP A s).filter (fun R => ¬ HeavyCoveredP A B R τ)).card : ℝ)
      ≤ (n : ℝ) ^ 2 * ((n.choose s : ℝ) * E) := hcard
    _ = (n : ℝ) ^ 2 * E * n.choose s := by ring

end RS3_PA_lemma_4_1

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (A B : Finset ℤ) (τ s : ℕ) (hB : B.card = A.card) (hτ : 1 ≤ τ) (hs : s ≤ A.card) :
    unifProb (sampleSpaceP A s) (fun R => ¬ HeavyCoveredP A B R τ) ≤
      (A.card : ℝ) ^ 2 * Real.exp (-((τ : ℝ) * s / (A.card : ℝ))) :=
  RS3_PA_lemma_4_1.main A B τ s hB hτ hs
