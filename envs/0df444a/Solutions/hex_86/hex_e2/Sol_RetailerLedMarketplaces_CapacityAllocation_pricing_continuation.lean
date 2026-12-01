-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.pricing_continuation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:00:07.915152+00:00
-- url     : https://prove2.me/submissions/32eef9a2-3558-4e93-9416-f8e5b20b0c2c

import Definitions.hex_29.hex_13.Def_RetailerLedMarketplaces_CapacityAllocation_Allocation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section

namespace RLMPricingAux
open RetailerLedMarketplaces.CapacityAllocation

/-- `betterResponse` attains the larger of the two payoffs. -/
lemma uM_better (p : Parameters) (v q : ℝ) (a b : ℝ × Steer) :
    uM p.c p.f p.lam v q (betterResponse p v q a b).1 (betterResponse p v q a b).2 =
      max (uM p.c p.f p.lam v q a.1 a.2) (uM p.c p.f p.lam v q b.1 b.2) := by
  unfold betterResponse
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.1 h))).symm

lemma better_mem (p : Parameters) (v q : ℝ) (a b : ℝ × Steer) :
    betterResponse p v q a b = a ∨ betterResponse p v q a b = b := by
  unfold betterResponse; split_ifs <;> simp

lemma better_first (p : Parameters) (v q : ℝ) (a b : ℝ × Steer) :
    betterResponse p v q a b = a ∨
      uM p.c p.f p.lam v q a.1 a.2 < uM p.c p.f p.lam v q b.1 b.2 := by
  unfold betterResponse; split_ifs with h
  · left; rfl
  · right; exact not_le.1 h

/-- Payoff of the selected response: the maximum over the six candidates. -/
lemma uM_response (p : Parameters) (v q : ℝ) :
    uM p.c p.f p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 =
      max (uM p.c p.f p.lam v q v .M) (max (uM p.c p.f p.lam v q v .T)
        (max (uM p.c p.f p.lam v q q .M) (max (uM p.c p.f p.lam v q q .T)
          (max (uM p.c p.f p.lam v q (v + 1) .M) (uM p.c p.f p.lam v q (v + 1) .T))))) := by
  unfold responseSBMT
  simp only [uM_better]

lemma response_mem (p : Parameters) (v q : ℝ) :
    responseSBMT p v q = (v, .M) ∨ responseSBMT p v q = (v, .T) ∨
    responseSBMT p v q = (q, .M) ∨ responseSBMT p v q = (q, .T) ∨
    responseSBMT p v q = (v + 1, .M) ∨ responseSBMT p v q = (v + 1, .T) := by
  unfold responseSBMT
  rcases better_mem p v q (v, .M) (betterResponse p v q (v, .T)
      (betterResponse p v q (q, .M) (betterResponse p v q (q, .T)
        (betterResponse p v q (v + 1, .M) (v + 1, .T))))) with h | h <;> rw [h]
  · left; rfl
  rcases better_mem p v q (v, .T) (betterResponse p v q (q, .M) (betterResponse p v q (q, .T)
        (betterResponse p v q (v + 1, .M) (v + 1, .T)))) with h | h <;> rw [h]
  · right; left; rfl
  rcases better_mem p v q (q, .M) (betterResponse p v q (q, .T)
        (betterResponse p v q (v + 1, .M) (v + 1, .T))) with h | h <;> rw [h]
  · right; right; left; rfl
  rcases better_mem p v q (q, .T) (betterResponse p v q (v + 1, .M) (v + 1, .T)) with h | h <;>
    rw [h]
  · right; right; right; left; rfl
  rcases better_mem p v q (v + 1, .M) (v + 1, .T) with h | h <;> rw [h]
  · right; right; right; right; left; rfl
  · right; right; right; right; right; rfl

lemma response_first (p : Parameters) (v q : ℝ) :
    responseSBMT p v q = (v, .M) ∨
      uM p.c p.f p.lam v q v .M <
        uM p.c p.f p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 := by
  rcases better_first p v q (v, .M) (betterResponse p v q (v, .T)
      (betterResponse p v q (q, .M) (betterResponse p v q (q, .T)
        (betterResponse p v q (v + 1, .M) (v + 1, .T))))) with h | h
  · left; exact h
  · right
    have e : responseSBMT p v q = betterResponse p v q (v, .M) (betterResponse p v q (v, .T)
      (betterResponse p v q (q, .M) (betterResponse p v q (q, .T)
        (betterResponse p v q (v + 1, .M) (v + 1, .T))))) := rfl
    rw [e, uM_better]
    exact lt_of_lt_of_le h (le_max_right _ _)

/-- Every price/steering pair is weakly dominated by one of the six candidates. -/
lemma uM_le_candidates (c f lam v q pM : ℝ) (S : Steer) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    uM c f lam v q pM S ≤
      max (uM c f lam v q v .M) (max (uM c f lam v q v .T)
        (max (uM c f lam v q q .M) (max (uM c f lam v q q .T)
          (max (uM c f lam v q (v + 1) .M) (uM c f lam v q (v + 1) .T))))) := by
  have h1 : 0 ≤ 1 - lam := by linarith
  have hv1 : v < v + 1 := lt_add_one v
  rcases lt_or_ge v pM with hpv | hpv
  · -- pricing above valuation: same as v + 1
    have : uM c f lam v q pM S = uM c f lam v q (v + 1) S := by
      by_cases hq : q ≤ v <;> cases S <;>
        simp [uM, qM, qT, hpv, not_le.2 hpv, hv1, not_le.2 hv1, hq]
    rw [this]
    cases S
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  rcases lt_or_ge v q with hqv | hqv
  · -- T prices above valuation: compare to (v, S)
    have k1 := mul_nonneg (sub_nonneg.2 hpv) hl0
    have k2 := mul_nonneg (sub_nonneg.2 hpv) h1
    have : uM c f lam v q pM S ≤ uM c f lam v q v S := by
      cases S <;> simp [uM, qM, qT, hpv, hqv, not_le.2 hqv] <;> nlinarith [k1, k2]
    refine le_trans this ?_
    cases S
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  rcases le_or_gt pM q with hpq | hpq
  · have k1 := mul_nonneg (sub_nonneg.2 hpq) hl0
    have k2 := mul_nonneg (sub_nonneg.2 hpq) h1
    have : uM c f lam v q pM S ≤ uM c f lam v q q S := by
      cases S <;> simp [uM, qM, qT, hpv, hqv, hpq, not_lt.2 hpq, not_lt.2 hqv, not_lt.2 hpv] <;> nlinarith [k1, k2]
    refine le_trans this ?_
    cases S
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _)))
  · have k1 := mul_nonneg (sub_nonneg.2 hpv) hl0
    have k2 := mul_nonneg (sub_nonneg.2 hpv) h1
    have hqv' : q < v := lt_of_lt_of_le hpq hpv
    have : uM c f lam v q pM S ≤ uM c f lam v q v S := by
      cases S <;> simp [uM, qM, qT, hpv, hqv, hpq, not_le.2 hpq, hqv', not_le.2 hqv',
        not_lt.2 hqv] <;> nlinarith [k1, k2]
    refine le_trans this ?_
    cases S
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma qT_nonneg (lam v pT pM : ℝ) (S : Steer) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ qT lam v pT pM S := by
  unfold qT; split_ifs <;> linarith

lemma qT_SBT_nonneg (lam v pT : ℝ) (S : Steer) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ qT_SBT lam v pT S := by
  unfold qT_SBT; split_ifs <;> linarith

lemma qT_SBT_le_one (lam v pT : ℝ) (S : Steer) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    qT_SBT lam v pT S ≤ 1 := by
  unfold qT_SBT; split_ifs <;> linarith

/-- If the valuation/self-steering candidate is weakly best, it is selected. -/
lemma response_eq_vM (p : Parameters) (v q : ℝ)
    (h : max (uM p.c p.f p.lam v q v .T)
        (max (uM p.c p.f p.lam v q q .M) (max (uM p.c p.f p.lam v q q .T)
          (max (uM p.c p.f p.lam v q (v + 1) .M) (uM p.c p.f p.lam v q (v + 1) .T)))) ≤
        uM p.c p.f p.lam v q v .M) :
    responseSBMT p v q = (v, .M) := by
  rcases response_first p v q with h' | h'
  · exact h'
  · exfalso
    rw [uM_response] at h'
    have := max_le (le_refl (uM p.c p.f p.lam v q v .M)) h
    linarith

section params
variable (p : Parameters)

lemma hc : 0 ≤ p.c := p.cost_nonneg
lemma hf0 : 0 ≤ p.f := p.fee_range.1
lemma hf1 : p.f ≤ 1 := p.fee_range.2
lemma hl0 : 0 ≤ p.lam := p.steering_range.1
lemma hl1 : p.lam ≤ 1 := p.steering_range.2

lemma denom_nonneg : 0 ≤ 1 - p.f * (1 - p.lam) := by
  have := hf1 p; have := hl0 p; have := hf0 p; have := hl1 p
  nlinarith [mul_le_mul this (le_refl (1 - p.lam)) (by linarith) (by linarith)]

lemma denom_zero (h : 1 - p.f * (1 - p.lam) = 0) : p.f = 1 ∧ p.lam = 0 := by
  have := hf1 p; have := hl0 p; have := hf0 p; have := hl1 p
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 (hf1 p)) (sub_nonneg.2 (hl0 p)),
    mul_nonneg (sub_nonneg.2 (hf1 p)) (hl0 p), mul_nonneg (hf0 p) (hl0 p)]

end params

/-- Key facts about the duopoly price on a viable market with a nonzero denominator. -/
lemma safePrice_facts (p : Parameters) (v : ℝ) (hV : Viable p v)
    (hD : 0 < 1 - p.f * (1 - p.lam)) :
    safePrice p v * (1 - p.f * (1 - p.lam)) = p.lam * v + p.c * (1 - p.lam) ∧
    safePrice p v ≤ v ∧ p.c ≤ (1 - p.f) * safePrice p v := by
  have hs : safePrice p v = pbarT p.c p.f p.lam v := by
    unfold safePrice; rw [if_neg hD.ne']
  have e : safePrice p v * (1 - p.f * (1 - p.lam)) = p.lam * v + p.c * (1 - p.lam) := by
    rw [hs, pbarT, div_mul_cancel₀ _ hD.ne']
  unfold Viable at hV
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p
  refine ⟨e, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hD
    nlinarith [mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 hV)]
  · by_contra hcon
    push Not at hcon
    -- (1-f) * sp < c, multiply by D
    have h2 := mul_lt_mul_of_pos_right hcon hD
    nlinarith [mul_nonneg l0 (sub_nonneg.2 hV), mul_nonneg (sub_nonneg.2 f1) l0]

/-- M's response to the duopoly price on a viable market. -/
lemma response_at_safePrice (p : Parameters) (v : ℝ) (hv : p.c ≤ v) (hV : Viable p v) :
    responseSBMT p v (safePrice p v) = (v, .M) := by
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  unfold Viable at hV
  apply response_eq_vM
  rcases (denom_nonneg p).lt_or_eq with hD | hD
  · obtain ⟨e, hsv, hsc⟩ := safePrice_facts p v hV hD
    set s := safePrice p v
    have hv1 : v < v + 1 := lt_add_one v
    have hs0 : 0 ≤ s := by nlinarith
    rcases hsv.lt_or_eq with hlt | heq
    · simp only [max_le_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [uM, qM, qT, hlt, not_lt.2 hlt.le, not_le.2 hlt, hlt.le, hv1, not_le.2 hv1] <;>
        nlinarith [mul_nonneg l0 (sub_nonneg.2 hV), mul_nonneg f0 (sub_nonneg.2 hsv),
          mul_nonneg l0 (mul_nonneg f0 (sub_nonneg.2 hsv)), mul_nonneg l0 (sub_nonneg.2 hsc),
          mul_nonneg (sub_nonneg.2 l1) (mul_nonneg f0 hs0), mul_nonneg l0 (sub_nonneg.2 hv),
          mul_nonneg l0 (mul_nonneg f0 hs0)]
    · rw [heq]
      simp only [max_le_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [uM, qM, qT, hv1, not_le.2 hv1] <;>
        nlinarith [mul_nonneg l0 (sub_nonneg.2 hV), mul_nonneg f0 (sub_nonneg.2 hsv),
          mul_nonneg (sub_nonneg.2 l1) (mul_nonneg f0 (le_trans c0 hv)),
          mul_nonneg l0 (mul_nonneg f0 (le_trans c0 hv)), mul_nonneg l0 (sub_nonneg.2 hv)]
  · obtain ⟨hf, hl⟩ := denom_zero p hD.symm
    have hs : safePrice p v = v := by unfold safePrice; rw [if_pos hD.symm]
    rw [hs]
    have hv1 : v < v + 1 := lt_add_one v
    simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [uM, qM, qT, hv1, not_le.2 hv1, hf, hl] <;> nlinarith

/-- T's payoff against M's response never exceeds the duopoly payoff on a viable market. -/
lemma T_bound_viable (p : Parameters) (v : ℝ) (hv : p.c ≤ v) (hV : Viable p v)
    (hD : 0 < 1 - p.f * (1 - p.lam)) (q : ℝ) :
    uT p.c p.f p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 ≤
      (1 - p.lam) * ((1 - p.f) * safePrice p v - p.c) := by
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  obtain ⟨e, hsv, hsc⟩ := safePrice_facts p v hV hD
  unfold Viable at hV
  set s := safePrice p v
  have hR0 : 0 ≤ (1 - p.lam) * ((1 - p.f) * s - p.c) :=
    mul_nonneg (by linarith) (by linarith)
  have hv1 : v < v + 1 := lt_add_one v
  rcases lt_or_ge v q with hqv | hqv
  · have : qT p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 = 0 := by
      simp [qT, not_le.2 hqv]
    rw [uT, this, mul_zero]; exact hR0
  rcases le_or_gt ((1 - p.f) * q - p.c) 0 with hm | hm
  · have := qT_nonneg p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 l0 l1
    rw [uT]; nlinarith
  have hq0 : 0 < q := by nlinarith
  have hmax := uM_response p v q
  have hqM : uM p.c p.f p.lam v q q .M ≤
      uM p.c p.f p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 := by
    rw [hmax]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hvM : uM p.c p.f p.lam v q v .M ≤
      uM p.c p.f p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 := by
    rw [hmax]; exact le_max_left _ _
  have hfirst := response_first p v q
  have k1 : 0 ≤ v - p.c - p.f * q := by nlinarith
  rcases hqv.lt_or_eq with hlt | heq
  · rcases response_mem p v q with h | h | h | h | h | h <;> rw [h] at hqM hvM hfirst ⊢ <;>
      simp [uM, uT, qM, qT, hlt, not_lt.2 hlt.le, not_le.2 hlt, hlt.le, hv1, not_le.2 hv1]
        at hqM hvM hfirst ⊢
    · -- (v, M): q ≤ s
      have hqs : q ≤ s := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_right hcon hD
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 f1)) (sub_nonneg.2 hqs)]
    · nlinarith [mul_nonneg l0 k1]
    · nlinarith
    · nlinarith [mul_nonneg l0 k1]
    · nlinarith [mul_nonneg l0 k1]
    · nlinarith [mul_nonneg l0 k1]
  · subst heq
    rcases response_mem p q q with h | h | h | h | h | h <;> rw [h] at hqM hvM hfirst ⊢ <;>
      simp [uM, uT, qM, qT, hv1, not_le.2 hv1] at hqM hvM hfirst ⊢ <;>
      nlinarith [mul_nonneg l0 k1, mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 hsc)]

lemma safe_all (p : Parameters) (v : ℝ) (hv : p.c ≤ v) (hV : Viable p v) :
    safePrice p v ≤ v ∧ 0 ≤ safePrice p v ∧ p.c ≤ (1 - p.f) * safePrice p v ∧
      (safePrice p v < v ∨
        (safePrice p v = v ∧ (1 - p.lam) * ((1 - p.f) * v - p.c) = 0)) := by
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  rcases (denom_nonneg p).lt_or_eq with hD | hD
  · obtain ⟨e, hsv, hsc⟩ := safePrice_facts p v hV hD
    refine ⟨hsv, ?_, hsc, ?_⟩
    · by_contra hcon; push Not at hcon
      have := mul_neg_of_neg_of_pos hcon hD
      nlinarith [mul_nonneg l0 (le_trans c0 hv), mul_nonneg c0 (sub_nonneg.2 l1)]
    · rcases hsv.lt_or_eq with h | h
      · left; exact h
      · right; refine ⟨h, ?_⟩; rw [h] at e; nlinarith
  · obtain ⟨hf, hl⟩ := denom_zero p hD.symm
    have hs : safePrice p v = v := by unfold safePrice; rw [if_pos hD.symm]
    unfold Viable at hV
    rw [hs, hf, hl]
    rw [hf] at hV
    refine ⟨le_refl v, le_trans c0 hv, by linarith, Or.inr ⟨rfl, by nlinarith⟩⟩

lemma one_not_le_zero : ¬ (1 : ℝ) ≤ 0 := by norm_num

lemma isOptSBM (p : Parameters) (v : ℝ) (hv : p.c ≤ v) : IsOptSBM p.c p.lam v v .M := by
  have l0 := hl0 p; have l1 := hl1 p
  intro q S
  by_cases hq : q ≤ v <;> cases S <;> simp [uM_SBM, qM_SBM, hq] <;> nlinarith

lemma spne_SBT (p : Parameters) (v : ℝ) (hv : p.c ≤ v) :
    IsSPNE_SBT p.c p.f p.lam v (sellerPriceSBT p v) (steeringSBT p) := by
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  constructor
  · intro q S
    unfold steeringSBT
    by_cases h : 0 ≤ p.f * q
    · rw [if_pos h]
      by_cases hq : q ≤ v <;> cases S <;> simp [uM_SBT, qT_SBT, hq] <;> nlinarith
    · rw [if_neg h]
      push Not at h
      by_cases hq : q ≤ v <;> cases S <;> simp [uM_SBT, qT_SBT, hq] <;> nlinarith
  · intro q
    have hqn := qT_SBT_nonneg p.lam v q (steeringSBT p q) l0 l1
    have hq1 := qT_SBT_le_one p.lam v q (steeringSBT p q) l0 l1
    unfold sellerPriceSBT
    by_cases hV : Viable p v
    · rw [if_pos hV]
      unfold Viable at hV
      have hst : steeringSBT p v = .T := by
        unfold steeringSBT; rw [if_pos (mul_nonneg f0 (le_trans c0 hv))]
      rw [hst]
      have : uT_SBT p.c p.f p.lam v v .T = (1 - p.f) * v - p.c := by
        simp [uT_SBT, qT_SBT]
      rw [this]
      unfold uT_SBT
      by_cases hq : q ≤ v
      · rcases le_or_gt ((1 - p.f) * q - p.c) 0 with hm | hm
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 f1)]
      · have : qT_SBT p.lam v q (steeringSBT p q) = 0 := by simp [qT_SBT, hq]
        rw [this]; nlinarith
    · rw [if_neg hV]
      unfold Viable at hV; push Not at hV
      have h0 : uT_SBT p.c p.f p.lam v (v + 1) (steeringSBT p (v + 1)) = 0 := by
        simp [uT_SBT, qT_SBT, one_not_le_zero]
      rw [h0]
      unfold uT_SBT
      by_cases hq : q ≤ v
      · nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 f1)]
      · have : qT_SBT p.lam v q (steeringSBT p q) = 0 := by simp [qT_SBT, hq]
        rw [this]; simp

lemma uT_safe (p : Parameters) (v : ℝ) (hv : p.c ≤ v) (hV : Viable p v) :
    uT p.c p.f p.lam v (safePrice p v) v .M = (1 - p.lam) * ((1 - p.f) * safePrice p v - p.c) ∧
    uM p.c p.f p.lam v (safePrice p v) v .M =
      p.lam * (v - p.c) + (1 - p.lam) * p.f * safePrice p v ∧
    (safePrice p v < v → qM p.lam v (safePrice p v) v .M = p.lam ∧
      qT p.lam v (safePrice p v) v .M = 1 - p.lam) ∧
    (safePrice p v = v → qM p.lam v (safePrice p v) v .M = 1 ∧
      qT p.lam v (safePrice p v) v .M = 0) := by
  obtain ⟨hsv, hs0, hsc, hcase⟩ := safe_all p v hv hV
  rcases hcase with hlt | ⟨heq, hz⟩
  · refine ⟨?_, ?_, fun _ => ?_, fun h => absurd h hlt.ne⟩ <;>
      simp [uM, uT, qM, qT, hlt, not_lt.2 hlt.le, not_le.2 hlt, hlt.le] <;> ring
  · rw [heq]
    have e1 : qT p.lam v v v .M = 0 := by simp [qT]
    have e2 : qM p.lam v v v .M = 1 := by simp [qM]
    refine ⟨?_, ?_, fun h => absurd h (lt_irrefl v), fun _ => ⟨e2, e1⟩⟩
    · rw [uT, e1]; linear_combination (-1 : ℝ) * hz
    · rw [uM, e1, e2]; linear_combination hz

lemma spne_SBMT (p : Parameters) (v : ℝ) (hv : p.c ≤ v) :
    IsSPNE_SBMT p.c p.f p.lam v (sellerPriceSBMT p v) (responseSBMT p v) := by
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  constructor
  · intro q pM S
    rw [uM_response]
    exact uM_le_candidates _ _ _ _ _ _ _ l0 l1
  · intro q
    unfold sellerPriceSBMT
    by_cases hV : Viable p v
    · rw [if_pos hV, response_at_safePrice p v hv hV, (uT_safe p v hv hV).1]
      rcases (denom_nonneg p).lt_or_eq with hD | hD
      · exact T_bound_viable p v hv hV hD q
      · obtain ⟨hf, hl⟩ := denom_zero p hD.symm
        have hc0 : p.c = 0 := by unfold Viable at hV; rw [hf] at hV; linarith
        simp [uT, hf, hl, hc0]
    · rw [if_neg hV]
      unfold Viable at hV; push Not at hV
      have h0 : uT p.c p.f p.lam v (v + 1) (responseSBMT p v (v + 1)).1
          (responseSBMT p v (v + 1)).2 = 0 := by simp [uT, qT, one_not_le_zero]
      rw [h0]
      have hqn := qT_nonneg p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 l0 l1
      unfold uT
      by_cases hq : q ≤ v
      · nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 f1)]
      · have : qT p.lam v q (responseSBMT p v q).1 (responseSBMT p v q).2 = 0 := by
          simp [qT, hq]
        rw [this]; simp

/-- Response to an unviable no-sale quote. -/
lemma response_unviable (p : Parameters) (v : ℝ) (hv : p.c ≤ v) :
    responseSBMT p v (v + 1) = (v, .M) := by
  have l0 := hl0 p; have l1 := hl1 p
  apply response_eq_vM
  have hv1 : v < v + 1 := lt_add_one v
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [uM, qM, qT, hv1, not_le.2 hv1] <;> nlinarith

end RLMPricingAux

open RLMPricingAux in
theorem solution (p : RetailerLedMarketplaces.CapacityAllocation.Parameters) :
    ∀ v ∈ Ici p.c, RetailerLedMarketplaces.CapacityAllocation.PricingReport p v := by
  open RetailerLedMarketplaces.CapacityAllocation in
  intro v hv
  rw [mem_Ici] at hv
  have l0 := hl0 p; have l1 := hl1 p; have f0 := hf0 p; have f1 := hf1 p; have c0 := hc p
  refine ⟨⟨isOptSBM p v hv, spne_SBT p v hv, spne_SBMT p v hv⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [quantityM, qM_SBM]
  · simp [outcomeM, uM_SBM, qM_SBM, piSBM]
  · simp [outcomeT]
  · intro hV
    obtain ⟨hsv, hs0, hsc, hcase⟩ := safe_all p v hv hV
    have hst : steeringSBT p v = .T := by
      unfold steeringSBT; rw [if_pos (mul_nonneg f0 (le_trans c0 hv))]
    have hT := uT_safe p v hv hV
    have hR := response_at_safePrice p v hv hV
    refine ⟨by simp [sellerPriceSBT, hV], hst, ?_, ?_, ?_, by simp [sellerPriceSBMT, hV], hR,
      ?_, ?_, hsv, ?_, ?_⟩
    · simp [quantityT, sellerPriceSBT, hV, hst, qT_SBT]
    · simp [outcomeM, sellerPriceSBT, hV, hst, uM_SBT, qT_SBT, piSBT_M]
    · simp [outcomeT, sellerPriceSBT, hV, hst, uT_SBT, qT_SBT, piSBT_T]
    · simp only [outcomeM, sellerPriceSBMT, if_pos hV, hR]; exact hT.2.1
    · simp only [outcomeT, sellerPriceSBMT, if_pos hV, hR]; exact hT.1
    · intro h
      simp only [quantityM, quantityT, sellerPriceSBMT, if_pos hV, hR]; exact hT.2.2.1 h
    · intro h
      simp only [quantityM, quantityT, sellerPriceSBMT, if_pos hV, hR]; exact hT.2.2.2 h
  · intro hV
    have hR := response_unviable p v hv
    have hv1 : v < v + 1 := lt_add_one v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [quantityT, sellerPriceSBT, hV, qT_SBT, one_not_le_zero]
    · simp [quantityT, sellerPriceSBMT, hV, qT, one_not_le_zero]
    · simp [outcomeT, sellerPriceSBT, hV, uT_SBT, qT_SBT, one_not_le_zero]
    · simp [outcomeT, sellerPriceSBMT, hV, uT, qT, one_not_le_zero]
    · simp [outcomeM, sellerPriceSBT, hV, uM_SBT, qT_SBT, one_not_le_zero]
    · simp only [outcomeM, sellerPriceSBMT, if_neg hV, hR]
      simp [uM, qM, qT, hv1, not_le.2 hv1]
  · intro m t
    cases m <;> cases t
    · simp [outcomeM, outcomeT]
    · by_cases hV : Viable p v
      · have hst : steeringSBT p v = .T := by
          unfold steeringSBT; rw [if_pos (mul_nonneg f0 (le_trans c0 hv))]
        have hV' : p.c ≤ (1 - p.f) * v := hV
        constructor
        · simp [outcomeM, sellerPriceSBT, hV, hst, uM_SBT, qT_SBT]; nlinarith
        · simp [outcomeT, sellerPriceSBT, hV, hst, uT_SBT, qT_SBT]; linarith
      · simp [outcomeM, outcomeT, sellerPriceSBT, hV, uM_SBT, uT_SBT, qT_SBT, one_not_le_zero]
    · simp [outcomeM, outcomeT, uM_SBM, qM_SBM]; linarith
    · by_cases hV : Viable p v
      · obtain ⟨hsv, hs0, hsc, hcase⟩ := safe_all p v hv hV
        have hT := uT_safe p v hv hV
        have hR := response_at_safePrice p v hv hV
        simp only [outcomeM, outcomeT, sellerPriceSBMT, if_pos hV, hR, if_true]
        rw [hT.1, hT.2.1]
        constructor
        · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 l1) f0) hs0]
        · nlinarith
      · have hR := response_unviable p v hv
        have hv1 : v < v + 1 := lt_add_one v
        simp only [outcomeM, outcomeT, sellerPriceSBMT, if_neg hV, hR, if_true]
        simp [uM, uT, qM, qT, hv1, not_le.2 hv1]
        linarith
