-- Prove2me | solution 1 for FairShareAlmostAll.Slack.serve_fractional_agents
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:27.251299+00:00
-- url     : https://prove2.me/submissions/9ffab0c3-53db-45f8-a443-f92202273fd7

import Mathlib
import Theorems.hex_72.hex_b4.Thm_FairShareAlmostAll_Slack_faithful_rounding
import Theorems.hex_68.hex_b3.Thm_FairShareAlmostAll_Slack_total_fractional_entitlement
import Theorems.hex_db.hex_64.Thm_FairShareAlmostAll_Slack_capping_preserves_target

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_SERVE

lemma target_pos {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X) :
    0 < target X i := by
  unfold active at hi; simpa using hi

lemma capped_nonneg {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X) (g : Fin m) :
    0 ≤ capped X i g := by
  unfold capped
  exact le_min (div_nonneg (X.value_nonneg i g) (target_pos X i hi).le) zero_le_one

lemma capped_le_one {n m : ℕ} (X : Instance n m) (i : Fin n) (g : Fin m) :
    capped X i g ≤ 1 := by
  unfold capped; exact min_le_right _ _

lemma capped_anti {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X)
    (hanti : Antitone (X.value i)) {g g' : Fin m} (h : g ≤ g') :
    capped X i g' ≤ capped X i g := by
  unfold capped
  exact min_le_min_right _ (div_le_div_of_nonneg_right (hanti h) (target_pos X i hi).le)

/-- The reserved rank heading the block of `g`. -/
def blockHead {m : ℕ} (q : ℕ) (g : Fin m) : Fin m :=
  ⟨q * (g.val / q), lt_of_le_of_lt (Nat.mul_div_le g.val q) g.isLt⟩

lemma blockHead_mem {m : ℕ} (q : ℕ) (g : Fin m) : blockHead q g ∈ reserve q m := by
  unfold reserve blockHead
  simp [Nat.mul_mod_right]

lemma blockHead_le {m : ℕ} (q : ℕ) (g : Fin m) : blockHead q g ≤ g := by
  show q * (g.val / q) ≤ g.val
  exact Nat.mul_div_le g.val q

lemma fiber_card_le {m : ℕ} (q : ℕ) (hq : 0 < q) (r : Fin m) :
    (Finset.univ.filter (fun g : Fin m => blockHead q g = r)).card ≤ q := by
  have : (Finset.univ.filter (fun g : Fin m => blockHead q g = r)).card ≤
      (Finset.range q).card := by
    apply Finset.card_le_card_of_injOn (fun g : Fin m => g.val % q)
    · intro g _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.mod_lt _ hq
    · intro g hg g' hg' hmod
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      have e1 : q * (g.val / q) = r.val := by rw [← hg]; rfl
      have e2 : q * (g'.val / q) = r.val := by rw [← hg']; rfl
      have d1 := Nat.div_add_mod g.val q
      have d2 := Nat.div_add_mod g'.val q
      simp only at hmod
      apply Fin.ext
      omega
  simpa using this

lemma block_bound {n m : ℕ} (X : Instance n m) (q : ℕ) (hq : 0 < q) (i : Fin n)
    (hi : i ∈ active X) (hanti : Antitone (X.value i)) :
    cappedValue X i Finset.univ ≤ q * cappedValue X i (reserve q m) := by
  classical
  unfold cappedValue addVal
  calc ∑ g, capped X i g ≤ ∑ g, capped X i (blockHead q g) :=
        Finset.sum_le_sum (fun g _ => capped_anti X i hi hanti (blockHead_le q g))
    _ = ∑ r ∈ reserve q m, ∑ g ∈ Finset.univ.filter (fun g => blockHead q g = r),
          capped X i (blockHead q g) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro g _; exact blockHead_mem q g
    _ = ∑ r ∈ reserve q m,
          ((Finset.univ.filter (fun g : Fin m => blockHead q g = r)).card : ℝ) * capped X i r := by
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_congr rfl (g := fun _ => capped X i r)]
        · rw [Finset.sum_const, nsmul_eq_mul]
        · intro g hg; simp only [Finset.mem_filter] at hg; rw [hg.2]
    _ ≤ ∑ r ∈ reserve q m, (q : ℝ) * capped X i r := by
        apply Finset.sum_le_sum; intro r _
        apply mul_le_mul_of_nonneg_right _ (capped_nonneg X i hi r)
        exact_mod_cast fiber_card_le q hq r
    _ = q * ∑ r ∈ reserve q m, capped X i r := by rw [Finset.mul_sum]

end FSAA_SERVE

open FSAA_SERVE in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : SlackAssumptions X q)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (hD : ∀ i ∈ active X, certificate (X.value i) (X.entitlement i) (target X i) (D i))
    (x : Fin n → Finset (Fin m) → ℝ) (hx : Vertex X q D x) :
    ∃ A : Fin n → Finset (Fin m), PartialAllocation A ∧
      (∀ i, i ∉ fractionalAgents X q D x → A i = ∅) ∧
      ∀ i ∈ fractionalAgents X q D x, A i ⊆ reserve q m ∧ 1 ≤ cappedValue X i (A i) := by
  classical
  obtain ⟨⟨_, hq16, _, _, _, hanti⟩, _, _⟩ := id h
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set F := fractionalAgents X q D x with hFdef
  have hFact : ∀ i ∈ F, i ∈ active X := by
    intro i hi; rw [hFdef] at hi; unfold fractionalAgents at hi
    exact (Finset.mem_sdiff.mp hi).1
  have htot := total_fractional_entitlement X q h D hD x hx
  rw [← hFdef] at htot
  let u : Fin n → Fin m → ℝ := fun i g => if i ∈ active X then capped X i g else 0
  let y : Fin n → Fin m → ℝ := fun i g =>
    if i ∈ F ∧ g ∈ reserve q m then 2 * q * X.entitlement i else 0
  have hu : ∀ i g, 0 ≤ u i g := by
    intro i g; simp only [u]; split_ifs with hi
    · exact capped_nonneg X i hi g
    · exact le_rfl
  have hy : FractionalAllocation y := by
    refine ⟨fun i g => ?_, fun g => ?_⟩
    · simp only [y]; split_ifs
      · have := X.entitlement_pos i; positivity
      · exact le_rfl
    · by_cases hg : g ∈ reserve q m
      · have : ∑ i, y i g = ∑ i ∈ F, 2 * q * X.entitlement i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ F)]
          rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => i ∉ F))]
          · rw [add_zero]
            have : Finset.univ.filter (fun i => i ∈ F) = F := by ext; simp
            rw [this]
            apply Finset.sum_congr rfl; intro i hi; simp [y, hi, hg]
          · intro i hi; simp only [Finset.mem_filter] at hi; simp [y, hi.2]
        rw [this, ← Finset.mul_sum]
        calc 2 * (q : ℝ) * ∑ i ∈ F, X.entitlement i ≤ 2 * q * (1 / (2 * q)) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
          _ = 1 := by field_simp
      · have : ∑ i, y i g = 0 := Finset.sum_eq_zero (fun i _ => by simp [y, hg])
        rw [this]; norm_num
  have hbound : ∀ i g, 0 < y i g → u i g ≤ (fun _ => (1 : ℝ)) i := by
    intro i g _; simp only [u]; split_ifs
    · exact capped_le_one X i g
    · norm_num
  obtain ⟨L, _, hL⟩ := faithful_rounding u hu y hy (fun _ => 1) (fun _ => zero_le_one) hbound
  obtain ⟨A, hA⟩ : ∃ A, 0 < L.weight A := by
    by_contra hne
    push Not at hne
    have : ∑ a, L.weight a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (hne a) (L.nonneg a))
    rw [L.total] at this; norm_num at this
  obtain ⟨hpart, hval⟩ := hL A hA
  refine ⟨A, hpart, ?_, ?_⟩
  · intro i hi
    apply Finset.eq_empty_of_forall_notMem
    intro g hg
    have := (hval i).1 g hg
    simp [y, hi] at this
  · intro i hi
    have hiA := hFact i hi
    refine ⟨fun g hg => ?_, ?_⟩
    · have := (hval i).1 g hg
      by_contra hgR
      simp [y, hgR] at this
    · have h2 := (hval i).2
      have hb := X.entitlement_pos i
      have hcap := (capping_preserves_target X q h.1 i hiA (D i) (hD i hiA)).2
      have hblk := block_bound X q hq i hiA (hanti i)
      have hsum : ∑ g, y i g * u i g = 2 * q * X.entitlement i * cappedValue X i (reserve q m) := by
        unfold cappedValue addVal
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun g => g ∈ reserve q m)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun g => g ∉ reserve q m))]
        · rw [add_zero]
          have : Finset.univ.filter (fun g => g ∈ reserve q m) = reserve q m := by ext; simp
          rw [this]
          apply Finset.sum_congr rfl; intro g hg; simp [y, u, hi, hg, hiA]
        · intro g hg; simp only [Finset.mem_filter] at hg; simp [y, hg.2]
      have hval2 : 2 ≤ 2 * q * X.entitlement i * cappedValue X i (reserve q m) := by
        have h1 : 1 ≤ X.entitlement i * cappedValue X i Finset.univ := by
          rw [div_le_iff₀' hb] at hcap; linarith
        have h3 : X.entitlement i * cappedValue X i Finset.univ ≤
            X.entitlement i * (q * cappedValue X i (reserve q m)) :=
          mul_le_mul_of_nonneg_left hblk hb.le
        nlinarith
      have hAeq : ∑ g ∈ A i, u i g = cappedValue X i (A i) := by
        unfold cappedValue addVal
        apply Finset.sum_congr rfl; intro g _; simp [u, hiA]
      rw [hsum, hAeq] at h2
      linarith
