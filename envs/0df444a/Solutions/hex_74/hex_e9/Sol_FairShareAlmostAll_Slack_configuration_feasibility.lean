-- Prove2me | solution 1 for FairShareAlmostAll.Slack.configuration_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:53.029852+00:00
-- url     : https://prove2.me/submissions/44440998-d6c7-463c-b3a0-be91fbf5b899

import Mathlib
import Definitions.hex_a4.hex_8c.Def_FairShareAlmostAll_Slack_ConfigurationPolytope
import Theorems.hex_aa.hex_ab.Thm_FairShareAlmostAll_Slack_bucket_supply
import Theorems.hex_db.hex_64.Thm_FairShareAlmostAll_Slack_capping_preserves_target
import Theorems.hex_5f.hex_f9.Thm_FairShareAlmostAll_Slack_expected_requests

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_FEAS

lemma prob_add_compl {α : Type} [Fintype α] (D : FiniteLaw α) (E : α → Prop) :
    probability D E + probability D (fun a => ¬ E a) = 1 := by
  unfold probability
  rw [← Finset.sum_add_distrib, ← D.total]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a <;> simp [h]

lemma prob_nonneg {α : Type} [Fintype α] (D : FiniteLaw α) (E : α → Prop) :
    0 ≤ probability D E := by
  unfold probability
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact D.nonneg a
  · exact le_rfl

lemma bucket_one_card (q m : ℕ) : (bucket q m 1).card ≤ q := by
  have h1 : prefixSize q 1 = q := by
    unfold prefixSize prescribedSize
    simp
  have h0 : prefixSize q 0 = 0 := by
    unfold prefixSize
    simp
  calc (bucket q m 1).card ≤ (Finset.range q).card := by
        apply Finset.card_le_card_of_injOn (fun g => g.val)
        · intro g hg
          simp only [bucket, Finset.coe_filter, Finset.mem_univ, true_and, 
            h1, h0, Nat.sub_self] at hg
          simp only [Finset.coe_range, Set.mem_Iio]
          exact hg.2
        · intro a _ b _ hab
          exact Fin.ext hab
    _ = q := Finset.card_range q

lemma nonavoid_le {m : ℕ} (C : Finset (Fin m)) (D : FiniteLaw (Finset (Fin m))) (b : ℝ)
    (hb : ∀ g, probability D (fun P => g ∈ P) ≤ b) :
    probability D (fun P => ¬ Disjoint P C) ≤ C.card * b := by
  calc probability D (fun P => ¬ Disjoint P C)
      ≤ ∑ g ∈ C, probability D (fun P => g ∈ P) := by
        unfold probability
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro P _
        by_cases h : Disjoint P C
        · rw [if_neg (not_not.mpr h)]
          apply Finset.sum_nonneg
          intro g _
          split_ifs
          · exact D.nonneg P
          · exact le_rfl
        · rw [if_pos h]
          obtain ⟨g, hgP, hgC⟩ := Finset.not_disjoint_iff.mp h
          calc D.weight P = (if g ∈ P then D.weight P else 0) := by rw [if_pos hgP]
            _ ≤ ∑ g' ∈ C, (if g' ∈ P then D.weight P else 0) :=
              Finset.single_le_sum (f := fun g' => if g' ∈ P then D.weight P else 0)
                (fun g' _ => by
                  split_ifs
                  · exact D.nonneg P
                  · exact le_rfl) hgC
            _ = _ := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases hx : x ∈ P <;> simp [hx]
    _ ≤ ∑ g ∈ C, b := Finset.sum_le_sum (fun g _ => hb g)
    _ = C.card * b := by simp

lemma avoid_ge {m : ℕ} (q : ℕ) (D : FiniteLaw (Finset (Fin m))) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ g, probability D (fun P => g ∈ P) ≤ b) :
    1 - q * b ≤ avoidanceMass q D := by
  have h1 := prob_add_compl D (fun P => Disjoint P (bucket q m 1))
  have h2 := nonavoid_le (bucket q m 1) D b hb
  have h3 : ((bucket q m 1).card : ℝ) * b ≤ q * b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bucket_one_card q m) hb0
  unfold avoidanceMass
  linarith

lemma avoid_nonneg {m : ℕ} (q : ℕ) (D : FiniteLaw (Finset (Fin m))) :
    0 ≤ avoidanceMass q D := prob_nonneg _ _

lemma cw_nonneg {m : ℕ} (q : ℕ) (D : FiniteLaw (Finset (Fin m))) (P : Finset (Fin m)) :
    0 ≤ conditionedWeight q D P := by
  unfold conditionedWeight
  split_ifs
  · exact div_nonneg (D.nonneg P) (avoid_nonneg q D)
  · exact le_rfl

lemma cw_sum {m : ℕ} (q : ℕ) (D : FiniteLaw (Finset (Fin m))) (ha : 0 < avoidanceMass q D) :
    ∑ P, conditionedWeight q D P = 1 := by
  have : ∑ P, conditionedWeight q D P =
      (∑ P, if Disjoint P (bucket q m 1) then D.weight P else 0) / avoidanceMass q D := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro P _
    unfold conditionedWeight
    by_cases h : Disjoint P (bucket q m 1) <;> simp [h]
  rw [this]
  have h2 : (∑ P, if Disjoint P (bucket q m 1) then D.weight P else 0) = avoidanceMass q D := by
    unfold avoidanceMass probability
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : Disjoint P (bucket q m 1) <;> simp [h]
  rw [h2, div_self ha.ne']

lemma sum_support {m : ℕ} (q : ℕ) (D : FiniteLaw (Finset (Fin m))) (f : Finset (Fin m) → ℝ) :
    ∑ P ∈ configurationSupport q D, f P * conditionedWeight q D P =
      ∑ P, conditionedWeight q D P * f P := by
  unfold configurationSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  split_ifs with h
  · ring
  · have : conditionedWeight q D P = 0 := le_antisymm (not_lt.mp h) (cw_nonneg q D P)
    rw [this]; ring

lemma arith (q : ℝ) (hq : 16 ≤ q) (Wa c c' : ℝ) (hWa : Wa ≤ 1 - 15 / (2 * q))
    (hWa0 : 0 ≤ Wa) (hc : c ≤ (1 + 2 / q) * c') (hc0 : 0 ≤ c) :
    Wa * (q / (q - 1)) * c ≤ (1 - 3 / q) * c' := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hk0 : 0 ≤ q / (q - 1) := by positivity
  have hkey : (1 - 15 / (2 * q)) * (q / (q - 1)) * (1 + 2 / q) ≤ 1 - 3 / q := by
    rw [show (1 - 15 / (2 * q)) * (q / (q - 1)) * (1 + 2 / q) =
        (2 * q - 15) * (q + 2) / (2 * q * (q - 1)) by field_simp]
    rw [show 1 - 3 / q = (q - 3) / q by field_simp]
    rw [div_le_div_iff₀ (by positivity) hq0]
    nlinarith
  have hA : 0 ≤ (1 - 15 / (2 * q)) * (q / (q - 1)) := by
    apply mul_nonneg _ hk0
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  calc Wa * (q / (q - 1)) * c ≤ (1 - 15 / (2 * q)) * (q / (q - 1)) * c := by
        apply mul_le_mul_of_nonneg_right _ hc0
        exact mul_le_mul_of_nonneg_right hWa hk0
    _ ≤ (1 - 15 / (2 * q)) * (q / (q - 1)) * ((1 + 2 / q) * c') :=
        mul_le_mul_of_nonneg_left hc hA
    _ = (1 - 15 / (2 * q)) * (q / (q - 1)) * (1 + 2 / q) * c' := by ring
    _ ≤ (1 - 3 / q) * c' := by
        apply mul_le_mul_of_nonneg_right hkey
        have h2 : 0 < 2 / q := by positivity
        by_contra hneg
        push Not at hneg
        nlinarith

end FSAA_FEAS

open FSAA_FEAS in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : SlackAssumptions X q)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (hD : ∀ i ∈ active X, certificate (X.value i) (X.entitlement i) (target X i) (D i)) :
    (∀ i ∈ active X, 0 < avoidanceMass q (D i) ∧
      (∑ P, conditionedWeight q (D i) P) = 1 ∧
      (∀ P, 0 ≤ conditionedWeight q (D i) P) ∧
      (configurationSupport q (D i)).Nonempty ∧
      (∀ P ∈ configurationSupport q (D i), Configuration X q i P)) ∧
    Feasible X q D (conditionedPoint X q D) := by
  classical
  obtain ⟨hC, _hcap, hW⟩ := h
  obtain ⟨_hn, hq16, _hW1, hbq, _hact, _hanti⟩ := hC
  have hq16r : (16 : ℝ) ≤ q := by exact_mod_cast hq16
  have hqpos : (0 : ℝ) < q := by linarith
  -- q * b ≤ 1 / q
  have hqb : ∀ i, (q : ℝ) * X.entitlement i ≤ 1 / q := by
    intro i
    have := hbq i
    calc (q : ℝ) * X.entitlement i ≤ q * (1 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left this hqpos.le
      _ = 1 / q := by field_simp
  have hinvq : (1 : ℝ) / q ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num) hq16r
  have hbnn : ∀ i, 0 ≤ X.entitlement i := fun i => (X.entitlement_pos i).le
  have hmarg : ∀ i ∈ active X, ∀ g, probability (D i) (fun P => g ∈ P) ≤ X.entitlement i :=
    fun i hi => (hD i hi).2
  have ha : ∀ i ∈ active X, 1 - 1 / (q : ℝ) ≤ avoidanceMass q (D i) := by
    intro i hi
    have := avoid_ge q (D i) (X.entitlement i) (hbnn i) (hmarg i hi)
    linarith [hqb i]
  have hapos : ∀ i ∈ active X, 0 < avoidanceMass q (D i) := by
    intro i hi; linarith [ha i hi]
  -- the conditioned law
  let Q : Fin n → FiniteLaw (Finset (Fin m)) := fun i =>
    if hi : i ∈ active X then ⟨conditionedWeight q (D i), cw_nonneg q (D i), cw_sum q (D i) (hapos i hi)⟩
    else D i
  have hQw : ∀ i ∈ active X, (Q i).weight = conditionedWeight q (D i) := by
    intro i hi; simp [Q, hi]
  have hQmarg : ∀ i ∈ active X, ∀ g,
      probability (Q i) (fun P => g ∈ P) ≤ X.entitlement i / avoidanceMass q (D i) := by
    intro i hi g
    have hap := hapos i hi
    calc probability (Q i) (fun P => g ∈ P)
        ≤ probability (D i) (fun P => g ∈ P) / avoidanceMass q (D i) := by
          unfold probability
          rw [hQw i hi, Finset.sum_div]
          apply Finset.sum_le_sum
          intro P _
          by_cases hg : g ∈ P
          · rw [if_pos hg, if_pos hg]
            unfold conditionedWeight
            split_ifs
            · exact le_rfl
            · exact div_nonneg ((D i).nonneg P) hap.le
          · rw [if_neg hg, if_neg hg, zero_div]
      _ ≤ X.entitlement i / avoidanceMass q (D i) :=
          div_le_div_of_nonneg_right (hmarg i hi g) hap.le
  -- per-agent expected request bound
  have hexp : ∀ i ∈ active X, ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ P ∈ configurationSupport q (D i), request X q j i P * conditionedPoint X q D i P ≤
        X.entitlement i * (q / (q - 1)) * (bucket q m j).card := by
    intro i hi j hj
    have hap := hapos i hi
    have e1 := (expected_requests X q ⟨_hn, hq16, _hW1, hbq, _hact, _hanti⟩ i hi
      (X.entitlement i / avoidanceMass q (D i)) (div_nonneg (hbnn i) hap.le) (Q i)
      (hQmarg i hi)).2 j hj
    have e2 : ∑ P ∈ configurationSupport q (D i), request X q j i P * conditionedPoint X q D i P
        = expectation (Q i) (request X q j i) := by
      unfold expectation
      rw [hQw i hi, ← sum_support]
      apply Finset.sum_congr rfl
      intro P _
      unfold conditionedPoint
      rw [if_pos hi]
    rw [e2]
    refine le_trans e1 (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hq1 : (0 : ℝ) < 1 - 1 / q := by linarith
    calc X.entitlement i / avoidanceMass q (D i) ≤ X.entitlement i / (1 - 1 / q) :=
          div_le_div_of_nonneg_left (hbnn i) hq1 (ha i hi)
      _ = X.entitlement i * (q / (q - 1)) := by
          have : (q : ℝ) - 1 ≠ 0 := by linarith
          field_simp
  refine ⟨fun i hi => ⟨hapos i hi, cw_sum q (D i) (hapos i hi), cw_nonneg q (D i), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- support nonempty
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs := cw_sum q (D i) (hapos i hi)
    have : ∑ P, conditionedWeight q (D i) P = 0 := by
      apply Finset.sum_eq_zero
      intro P _
      have hP : P ∉ configurationSupport q (D i) := by rw [hne]; simp
      unfold configurationSupport at hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hP
      exact le_antisymm hP (cw_nonneg q (D i) P)
    linarith
  · -- support elements are configurations
    intro P hP
    unfold configurationSupport at hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    unfold conditionedWeight at hP
    split_ifs at hP with hdis
    · have hw : 0 < (D i).weight P := by
        by_contra hw
        push Not at hw
        have : (D i).weight P / avoidanceMass q (D i) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hw (avoid_nonneg q (D i))
        linarith
      exact ⟨(capping_preserves_target X q ⟨_hn, hq16, _hW1, hbq, _hact, _hanti⟩ i hi (D i)
        (hD i hi)).1 P hw, hdis⟩
    · exact absurd hP (lt_irrefl 0)
  · intro i P
    unfold conditionedPoint
    split_ifs
    · exact cw_nonneg q (D i) P
    · exact le_rfl
  · intro i P hiP
    unfold conditionedPoint
    split_ifs with hi
    · rcases hiP with h1 | h1
      · exact absurd hi h1
      · unfold configurationSupport at h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1
        exact le_antisymm h1 (cw_nonneg q (D i) P)
    · rfl
  · intro i hi
    have := sum_support q (D i) (fun _ => 1)
    simp only [one_mul, mul_one] at this
    rw [← cw_sum q (D i) (hapos i hi), ← this]
    apply Finset.sum_congr rfl
    intro P _
    unfold conditionedPoint
    rw [if_pos hi]
  · intro j hj
    have hj' : j - 1 ∈ Finset.Ico 1 (bucketCount q m) := by
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_Ico]
      omega
    have hj2 : j ∈ Finset.Icc 2 (bucketCount q m) := hj
    obtain ⟨_, _, _, _, _, _, hgrow, hsupply⟩ :=
      bucket_supply X q ⟨_hn, hq16, _hW1, hbq, _hact, _hanti⟩
    have hgr := hgrow j hj2
    have hsu := hsupply (j - 1) hj'
    set Wa := ∑ i ∈ active X, X.entitlement i with hWa
    have hWa0 : 0 ≤ Wa := Finset.sum_nonneg (fun i _ => hbnn i)
    have hWaW : Wa ≤ 1 - 15 / (2 * (q : ℝ)) := by
      refine le_trans ?_ hW
      unfold totalEntitlement
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hbnn i)
    calc ∑ i ∈ active X, ∑ P ∈ configurationSupport q (D i),
          request X q j i P * conditionedPoint X q D i P
        ≤ ∑ i ∈ active X, X.entitlement i * (q / (q - 1)) * (bucket q m j).card :=
          Finset.sum_le_sum (fun i hi => hexp i hi j hj)
      _ = Wa * (q / (q - 1)) * (bucket q m j).card := by
          rw [hWa, Finset.sum_mul, Finset.sum_mul]
      _ ≤ (1 - 3 / (q : ℝ)) * (bucket q m (j - 1)).card :=
          arith q hq16r Wa _ _ hWaW hWa0 hgr (by positivity)
      _ ≤ (ordinaryBucket q m (j - 1)).card := hsu
