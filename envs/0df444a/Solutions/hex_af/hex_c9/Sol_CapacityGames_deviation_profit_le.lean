-- Prove2me | solution 1 for CapacityGames.deviation_profit_le
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:50:08.840264+00:00
-- url     : https://prove2.me/submissions/a41a4410-7943-4898-bfb9-265d14eab34c

import Mathlib
import Definitions.hex_67.hex_b3.Def_CapacityGames_SetFunction
import Definitions.hex_0e.hex_8b.Def_CapacityGames_Model

open MeasureTheory

namespace CapacityGames

theorem marg_antitone_aux {N : Type*} [DecidableEq N] (f : Finset N → ℝ)
    (hf : LocalSubmodular f) (T : Finset N) (j : N) (hj : j ∈ T) (D : Finset N)
    (hD : Disjoint T D) :
    f (T ∪ D) - f ((T ∪ D).erase j) ≤ f T - f (T.erase j) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert k D hk ih =>
    have hkT : k ∉ T := fun h => Finset.disjoint_left.mp hD h (Finset.mem_insert_self _ _)
    have hD' : Disjoint T D := hD.mono_right (Finset.subset_insert _ _)
    have hjk : j ≠ k := fun h => hkT (h ▸ hj)
    have hkTD : k ∉ T ∪ D := by simp [hkT, hk]
    have hS : T ∪ insert k D = insert k (T ∪ D) := by
      ext x; simp
    have h1 := hf (insert k (T ∪ D)) j (by simp [hj]) k (Finset.mem_insert_self _ _) hjk
    have e1 : (insert k (T ∪ D)).erase k = T ∪ D := Finset.erase_insert hkTD
    have e2 : ((insert k (T ∪ D)).erase j).erase k = (T ∪ D).erase j := by
      rw [Finset.erase_right_comm, e1]
    rw [e1, e2] at h1
    rw [hS]
    linarith [ih hD']

theorem lemma_1_aux {N : Type*} [Fintype N] [DecidableEq N] (f : Finset N → ℝ)
    (hf : LocalSubmodular f) (S : Finset N) :
    ∑ i ∈ Finset.univ \ S, (f Finset.univ - f (Finset.univ.erase i)) ≤
      f Finset.univ - f S := by
  have key : ∀ D : Finset N, Disjoint S D →
      ∑ i ∈ D, (f Finset.univ - f (Finset.univ.erase i)) ≤ f (S ∪ D) - f S := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert k D hk ih =>
      intro hD
      have hkS : k ∉ S := fun h => Finset.disjoint_left.mp hD h (Finset.mem_insert_self _ _)
      have hD' : Disjoint S D := hD.mono_right (Finset.subset_insert _ _)
      have hkSD : k ∉ S ∪ D := by simp [hkS, hk]
      have hS : S ∪ insert k D = insert k (S ∪ D) := by
        ext x; simp
      set T := insert k (S ∪ D)
      have hm := marg_antitone_aux f hf T k (Finset.mem_insert_self _ _) (Finset.univ \ T)
        Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _),
        show T.erase k = S ∪ D from Finset.erase_insert hkSD] at hm
      rw [Finset.sum_insert hk, hS]
      linarith [ih hD']
  have := key (Finset.univ \ S) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at this

theorem buyer_profit_le_aux {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid)
    (hsub : LocalSubmodular (scOptValue G))
    (Δ : N → (N → ℝ) → ℝ) (hΔ : ∀ i, ∀ t ∈ G.capSet, 0 ≤ Δ i t) (hcons : Consistent G Δ)
    (p : Choice N Ω) (hp : BidFeasible G (barBids G Δ) p) :
    buyerProfit G (barBids G Δ) p ≤
      scOptValue G Finset.univ -
        ∑ j, (scOptValue G Finset.univ - scOptValue G (Finset.univ.erase j)) := by
  obtain ⟨⟨htcap, _, hV, hC⟩, _⟩ := hp
  have := hG.prob
  set B := barBids G Δ
  set f := scOptValue G
  set a : N → ℝ := fun i => (B i).R p.t - G.E i p.t
  have hInt : Integrable (fun D => G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) G.μ :=
    hV.sub (integrable_finsetSum _ fun i _ => (hC i).add (integrable_const _))
  have hbp : buyerProfit G B p = scProfit G p - ∑ i, a i := by
    unfold buyerProfit scProfit
    have : (fun D => G.V D (p.s D) - ∑ i, ((B i).P (p.s D) + (B i).R p.t)) =
        fun D => (G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) - ∑ i, a i := by
      funext D
      simp only [a, B, barBids, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [this, integral_sub hInt (integrable_const _), integral_const]
    simp
  set S := support p.t
  have hc := (hcons S).1 p ⟨htcap, ‹_›, hV, hC⟩ subset_rfl
  have hl := lemma_1_aux f hsub S
  have hSdiff : Finset.univ \ S = Finset.univ.filter (fun i => p.t i = 0) := by
    ext i; simp [S, support]
  rw [hSdiff, Finset.sum_filter] at hl
  have hSf : ∑ j ∈ S, Δ j p.t = ∑ j, if p.t j ≠ 0 then Δ j p.t else 0 := by
    simp only [S, support]; rw [Finset.sum_filter]
  rw [hSf] at hc
  have hpt : ∀ i, f Finset.univ - f (Finset.univ.erase i) ≤
      a i + (if p.t i ≠ 0 then Δ i p.t else 0) +
        (if p.t i = 0 then f Finset.univ - f (Finset.univ.erase i) else 0) := by
    intro i
    have hd := hΔ i p.t htcap
    by_cases ht : p.t i = 0
    · have hE := hG.E_zero i p.t ht
      simp only [a, B, barBids, ht, hE]
      split_ifs <;> simp_all
    · by_cases hK : i ∈ contributors G
      · simp only [a, B, barBids, hK, ht]; simp [ht, f]; linarith
      · have : ¬ (f (Finset.univ.erase i) < f Finset.univ) := by
          simpa [contributors, contribSet, f] using hK
        simp only [a, B, barBids, hK, ht]; simp [ht]
        linarith [not_lt.mp this]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [hbp]
  linarith

theorem buyerProfit_barBids_eq {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid) (Δ : N → (N → ℝ) → ℝ) (p : Choice N Ω)
    (hp : SCFeasible G p) :
    buyerProfit G (barBids G Δ) p =
      scProfit G p - ∑ i, ((barBids G Δ i).R p.t - G.E i p.t) := by
  obtain ⟨_, _, hV, hC⟩ := hp
  have := hG.prob
  have hInt : Integrable (fun D => G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) G.μ :=
    hV.sub (integrable_finsetSum _ fun i _ => (hC i).add (integrable_const _))
  unfold buyerProfit scProfit
  have : (fun D => G.V D (p.s D) - ∑ i, ((barBids G Δ i).P (p.s D) + (barBids G Δ i).R p.t)) =
      fun D => (G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) -
        ∑ i, ((barBids G Δ i).R p.t - G.E i p.t) := by
    funext D
    simp only [barBids, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [this, integral_sub hInt (integrable_const _), integral_const]
  simp


theorem buyer_value_drop_one_aux {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid)
    (hsub : LocalSubmodular (scOptValue G))
    (Δ : N → (N → ℝ) → ℝ) (hΔ : ∀ i, ∀ t ∈ G.capSet, 0 ≤ Δ i t) (hcons : Consistent G Δ)
    (i : N) :
    IsGreatest (buyerValues G (barBids G Δ) (Finset.univ.erase i))
        (buyerOptValue G (barBids G Δ) (Finset.univ.erase i)) ∧
      IsGreatest (buyerValues G (barBids G Δ) Finset.univ)
        (buyerOptValue G (barBids G Δ) Finset.univ) ∧
      buyerOptValue G (barBids G Δ) (Finset.univ.erase i) =
        buyerOptValue G (barBids G Δ) Finset.univ ∧
      buyerOptValue G (barBids G Δ) Finset.univ =
        ∑ j, scOptValue G (Finset.univ.erase j) -
          ((Fintype.card N : ℝ) - 1) * scOptValue G Finset.univ := by
  set f := scOptValue G
  set v := f Finset.univ - ∑ j, (f Finset.univ - f (Finset.univ.erase j)) with hv
  -- every feasible choice with support in S is bounded by f S
  have hle : ∀ (S : Finset N) (q : Choice N Ω), SCFeasible G q → support q.t ⊆ S →
      scProfit G q ≤ f S := by
    intro S q hq hqS
    have h1 := (hcons S).1 q hq hqS
    have h2 : 0 ≤ ∑ j ∈ S, Δ j q.t := Finset.sum_nonneg fun j _ => hΔ j q.t hq.1
    linarith
  have hmono : ∀ S T : Finset N, S ⊆ T → f S ≤ f T := by
    intro S T hST
    obtain ⟨q, hq, hqS, hqv, _⟩ := (hcons S).2
    exact (le_of_eq hqv.symm).trans (hle T q hq (hqS.trans hST))
  obtain ⟨p, hp, hpS, hpv, hpΔ⟩ := (hcons (Finset.univ.erase i)).2
  have hΔS : ∑ j ∈ Finset.univ.erase i, Δ j p.t = 0 := by linarith
  have hΔ0 : ∀ j ∈ Finset.univ.erase i, Δ j p.t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hΔ j p.t hp.1).mp hΔS
  have hti : p.t i = 0 := by
    by_contra h
    have : i ∈ support p.t := by simp [support, h]
    simpa using hpS this
  have hpB : BidFeasible G (barBids G Δ) p := ⟨hp, fun j => hp.2.2.2 j⟩
  -- the buyer profit of p equals v
  have hval : buyerProfit G (barBids G Δ) p = v := by
    rw [buyerProfit_barBids_eq G hG Δ p hp, hpv, hv]
    change f (Finset.univ.erase i) - _ = _
    have hfi : f (Finset.univ.erase i) =
        f Finset.univ - (f Finset.univ - f (Finset.univ.erase i)) := by ring
    rw [hfi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hti' : (barBids G Δ i).R p.t - G.E i p.t = 0 := by
      simp [barBids, hti, hG.E_zero i p.t hti]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hti']
    have : ∀ j ∈ Finset.univ.erase i,
        (barBids G Δ j).R p.t - G.E j p.t = f Finset.univ - f (Finset.univ.erase j) := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hm : f (Finset.univ.erase j) ≤ f Finset.univ := hmono _ _ (Finset.subset_univ _)
      by_cases htj : p.t j = 0
      · -- j is not in the support: its marginal value is 0
        have hE := hG.E_zero j p.t htj
        by_cases hK : j ∈ contributors G
        · exfalso
          have hK' : f (Finset.univ.erase j) < f Finset.univ := by
            simpa [contributors, contribSet, f] using hK
          have hsupp : support p.t ⊆ (Finset.univ.erase i).erase j := by
            intro k hk
            have hk' := hpS hk
            refine Finset.mem_erase.mpr ⟨?_, hk'⟩
            rintro rfl
            simp [support, htj] at hk
          have h1 := hle _ p hp hsupp
          have h2 := hsub Finset.univ i (Finset.mem_univ _) j (Finset.mem_univ _) hji.symm
          linarith
        · have : ¬ f (Finset.univ.erase j) < f Finset.univ := by
            simpa [contributors, contribSet, f] using hK
          simp [barBids, hK, hE]
          linarith [not_lt.mp this]
      · by_cases hK : j ∈ contributors G
        · simp [barBids, hK, htj, hΔ0 j hj, f]
        · have : ¬ f (Finset.univ.erase j) < f Finset.univ := by
            simpa [contributors, contribSet, f] using hK
          simp [barBids, hK]
          linarith [not_lt.mp this]
    rw [Finset.sum_congr rfl this]
    ring
  have hub : ∀ S : Finset N, v ∈ upperBounds (buyerValues G (barBids G Δ) S) := by
    rintro S _ ⟨q, ⟨hq, _⟩, rfl⟩
    exact buyer_profit_le_aux G hG hsub Δ hΔ hcons q hq
  have hgS : IsGreatest (buyerValues G (barBids G Δ) (Finset.univ.erase i)) v :=
    ⟨⟨p, ⟨hpB, hpS⟩, hval⟩, hub _⟩
  have hgN : IsGreatest (buyerValues G (barBids G Δ) Finset.univ) v :=
    ⟨⟨p, ⟨hpB, Finset.subset_univ _⟩, hval⟩, hub _⟩
  have eS : buyerOptValue G (barBids G Δ) (Finset.univ.erase i) = v := hgS.csSup_eq
  have eN : buyerOptValue G (barBids G Δ) Finset.univ = v := hgN.csSup_eq
  refine ⟨eS ▸ hgS, eN ▸ hgN, eS.trans eN.symm, ?_⟩
  rw [eN, hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem deviation_profit_le_aux {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid)
    (hsub : LocalSubmodular (scOptValue G))
    (Δ : N → (N → ℝ) → ℝ) (hΔ : ∀ i, ∀ t ∈ G.capSet, 0 ≤ Δ i t) (hcons : Consistent G Δ)
    (i : N) (b : Bid N) (q : Choice N Ω)
    (hq : BidFeasible G (Function.update (barBids G Δ) i b) q)
    (hout : buyerOptValue G (barBids G Δ) (Finset.univ.erase i) ≤
      buyerProfit G (Function.update (barBids G Δ) i b) q) :
    supplierProfit G (Function.update (barBids G Δ) i b) i q ≤
      scOptValue G Finset.univ - scOptValue G (Finset.univ.erase i) := by
  have := hG.prob
  set f := scOptValue G
  set B := barBids G Δ
  set B' := Function.update B i b
  set m : N → ℝ := fun j => f Finset.univ - f (Finset.univ.erase j)
  set a : N → ℝ := fun j => (B j).R q.t - G.E j q.t
  obtain ⟨hqs, hP⟩ := hq
  obtain ⟨htcap, hsX, hV, hC⟩ := hqs
  -- monotonicity of f
  have hle : ∀ (S : Finset N) (p : Choice N Ω), SCFeasible G p → support p.t ⊆ S →
      scProfit G p ≤ f S := by
    intro S p hp hpS
    have h1 := (hcons S).1 p hp hpS
    have h2 : 0 ≤ ∑ j ∈ S, Δ j p.t := Finset.sum_nonneg fun j _ => hΔ j p.t hp.1
    linarith
  have hmono : ∀ S T : Finset N, S ⊆ T → f S ≤ f T := by
    intro S T hST
    obtain ⟨p, hp, hpS, hpv, _⟩ := (hcons S).2
    exact (le_of_eq hpv.symm).trans (hle T p hp (hpS.trans hST))
  have hm0 : ∀ j, 0 ≤ m j := fun j => by
    have := hmono _ _ (Finset.subset_univ (Finset.univ.erase j)); simp only [m]; linarith
  -- the outside option equals f(N) - Σ m
  have hv : buyerOptValue G B (Finset.univ.erase i) = f Finset.univ - ∑ j, m j := by
    obtain ⟨_, _, h3, h4⟩ := buyer_value_drop_one_aux G hG hsub Δ hΔ hcons i
    rw [h3, h4, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  -- payments cancel: Π_C = Π_B' + π_i + Σ_{j≠i} a_j
  have hdec : scProfit G q = buyerProfit G B' q + supplierProfit G B' i q +
      ∑ j ∈ Finset.univ.erase i, a j := by
    have hpt : ∀ D, G.V D (q.s D) - ∑ j, (G.C j (q.s D) + G.E j q.t) =
        (G.V D (q.s D) - ∑ j, ((B' j).P (q.s D) + (B' j).R q.t)) +
          ((B' i).R q.t - G.E i q.t + (B' i).P (q.s D) - G.C i (q.s D)) +
          ∑ j ∈ Finset.univ.erase i, a j := by
      intro D
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : ∀ j ∈ Finset.univ.erase i, (B' j).P (q.s D) + (B' j).R q.t =
          G.C j (q.s D) + G.E j q.t + a j := by
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [B', Function.update_of_ne hji, a]
        simp only [B, barBids]
        ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib]
      ring
    have hIbuy : Integrable (fun D => G.V D (q.s D) - ∑ j, ((B' j).P (q.s D) + (B' j).R q.t))
        G.μ := hV.sub (integrable_finsetSum _ fun j _ => (hP j).add (integrable_const _))
    have hIsup : Integrable
        (fun D => (B' i).R q.t - G.E i q.t + (B' i).P (q.s D) - G.C i (q.s D)) G.μ :=
      ((integrable_const _).add (hP i)).sub (hC i)
    unfold scProfit buyerProfit supplierProfit
    simp_rw [hpt]
    have h1 := integral_add (hIbuy.add hIsup)
      (integrable_const (μ := G.μ) (∑ j ∈ Finset.univ.erase i, a j))
    have h2 := integral_add hIbuy hIsup
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const]
    simp
  -- per-supplier bound
  have hpj : ∀ j, j ≠ i → m j ≤
      a j + (if q.t j ≠ 0 then Δ j q.t else 0) + (if q.t j = 0 then m j else 0) := by
    intro j _
    have hd := hΔ j q.t htcap
    by_cases ht : q.t j = 0
    · have hE := hG.E_zero j q.t ht
      simp only [a, B, barBids, ht, hE]
      split_ifs <;> simp_all
    · by_cases hK : j ∈ contributors G
      · simp only [a, B, barBids, hK, ht]; simp [ht, m, f]; linarith
      · have : ¬ (f (Finset.univ.erase j) < f Finset.univ) := by
          simpa [contributors, contribSet, f] using hK
        simp only [a, B, barBids, hK, ht]; simp [ht, m]
        linarith [not_lt.mp this]
  have hsum : ∑ j ∈ Finset.univ.erase i, (m j - a j) ≤
      ∑ j, ((if q.t j ≠ 0 then Δ j q.t else 0) + (if q.t j = 0 then m j else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : 0 ≤ (if q.t i ≠ 0 then Δ i q.t else 0) + (if q.t i = 0 then m i else 0) := by
      have := hΔ i q.t htcap; have := hm0 i
      split_ifs <;> linarith
    have : ∑ j ∈ Finset.univ.erase i, (m j - a j) ≤ ∑ j ∈ Finset.univ.erase i,
        ((if q.t j ≠ 0 then Δ j q.t else 0) + (if q.t j = 0 then m j else 0)) :=
      Finset.sum_le_sum fun j hj => by linarith [hpj j (Finset.ne_of_mem_erase hj)]
    linarith
  -- consistency and Lemma 1 on the support of q
  set S := support q.t
  have hc := (hcons S).1 q ⟨htcap, hsX, hV, hC⟩ subset_rfl
  have hl := lemma_1_aux f hsub S
  have hSdiff : Finset.univ \ S = Finset.univ.filter (fun j => q.t j = 0) := by
    ext j; simp [S, support]
  rw [hSdiff, Finset.sum_filter] at hl
  have hSf : ∑ j ∈ S, Δ j q.t = ∑ j, if q.t j ≠ 0 then Δ j q.t else 0 := by
    simp only [S, support]; rw [Finset.sum_filter]
  rw [hSf] at hc
  rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hmi : ∑ j, m j = m i + ∑ j ∈ Finset.univ.erase i, m j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  change supplierProfit G B' i q ≤ m i
  rw [hv] at hout
  have hl' : ∑ j, (if q.t j = 0 then m j else 0) ≤ f Finset.univ - f S := hl
  linarith

end CapacityGames

open CapacityGames in
theorem solution {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid)
    (hsub : LocalSubmodular (scOptValue G))
    (Δ : N → (N → ℝ) → ℝ) (hΔ : ∀ i, ∀ t ∈ G.capSet, 0 ≤ Δ i t) (hcons : Consistent G Δ)
    (i : N) (b : Bid N) (q : Choice N Ω)
    (hq : BidFeasible G (Function.update (barBids G Δ) i b) q)
    (hout : buyerOptValue G (barBids G Δ) (Finset.univ.erase i) ≤
      buyerProfit G (Function.update (barBids G Δ) i b) q) :
    supplierProfit G (Function.update (barBids G Δ) i b) i q ≤
      scOptValue G Finset.univ - scOptValue G (Finset.univ.erase i) :=
  deviation_profit_le_aux G hG hsub Δ hΔ hcons i b q hq hout
