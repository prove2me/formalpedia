-- Prove2me | solution 1 for LogUtilityMarketMaker.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:02:36.559895+00:00
-- url     : https://prove2.me/submissions/69bae338-07ea-4d82-8eb9-7f2a1635a091

import Mathlib
import Definitions.hex_42.hex_6b.Def_LogUtilityMarketMaker_BooleanMarket
open LogUtilityMarketMaker Finset Filter Topology

private lemma cap {n k : ℕ} (F : Fin k → TwoClause n) (x : Fin n → Bool) :
    numSatisfied F x ≤ k := by
  simpa [numSatisfied] using Finset.card_filter_le (s := univ) (fun i => (F i).Sat x)

private lemma upperCost {n k : ℕ} (hk1 : 1 ≤ k) (F : Fin k → TwoClause n)
    {C0 qty : ℝ} (hC0 : 0 < C0) (hqty : 0 < qty) :
    cost C0 (boolState F qty) - (k:ℝ)*qty < C0 := by
  let q := boolState F qty
  let c := C0 + (k:ℝ)*qty
  have hq (x) : q x ≤ (k:ℝ)*qty := by
    rw [show q x = qty * numSatisfied F x from rfl, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap F x)) hqty.le
  have hmax : qmax q < c := lt_of_le_of_lt (ciSup_le hq) (by unfold c; linarith)
  let j : Fin k := ⟨0,hk1⟩
  let f := F j
  let y : Fin n → Bool := fun i => if i = f.i₁ then !f.s₁ else !f.s₂
  have hy : ¬ f.Sat y := by simp [TwoClause.Sat, y, f.distinct.symm]
  have hyk : numSatisfied F y < k := by
    have ht : (univ.filter fun i => (F i).Sat y) ⊂ univ := filter_ssubset.mpr ⟨j,mem_univ _,hy⟩
    simpa [numSatisfied] using card_lt_card ht
  have hgt : Real.log C0 < utility q c := by
    unfold utility
    rw [one_div, lt_inv_mul_iff₀ (by positivity : 0 < (Fintype.card (Fin n → Bool) : ℝ))]
    calc
      _ = ∑ _ : Fin n → Bool, Real.log C0 := by simp
      _ < _ := by
        apply sum_lt_sum
        · intro i _; exact Real.log_le_log hC0 (by unfold c; linarith [hq i])
        · refine ⟨y,mem_univ _,Real.log_lt_log hC0 ?_⟩
          have hlt := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hyk : (numSatisfied F y:ℝ) < k) hqty
          unfold c q boolState
          linarith
  have hcont : ContinuousAt (utility q) c := by
    have aux (s : Finset (Fin n → Bool)) :
        ContinuousAt (fun z => ∑ i ∈ s, Real.log (z - q i)) c := by
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | @insert i s hi ih =>
        simp only [sum_insert hi]
        exact ((continuousAt_id.sub continuousAt_const).log
          (show c-q i ≠ 0 by unfold c; linarith [hq i])).add ih
    exact continuousAt_const.mul (aux univ)
  have he := (lt_mem_nhds hmax).and (hcont.eventually (lt_mem_nhds hgt))
  obtain ⟨x,hxc,hx,hux⟩ := he.exists_lt
  have hb : BddBelow {p : ℝ | qmax q < p ∧ Real.log C0 ≤ utility q p} :=
    ⟨qmax q, fun _ h => h.1.le⟩
  have hle : cost C0 q ≤ x := csInf_le hb ⟨hx,hux.le⟩
  change cost C0 q - (k:ℝ)*qty < C0
  unfold c at hxc
  linarith


private theorem gap {Ω : Type*} [Fintype Ω] [Nonempty Ω] (q : Ω → ℝ)
    (ω : Ω) {C0 : ℝ} (hC0 : 0 < C0) (hω : ∀ i, q i ≤ q ω) : q ω < cost C0 q := by
  let S := {x : ℝ | qmax q < x ∧ Real.log C0 ≤ utility q x}
  let N := Fintype.card Ω
  have hN : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hmem : q ω+C0 ∈ S := by
    refine ⟨lt_of_le_of_lt (ciSup_le hω) (by linarith),?_⟩
    unfold utility
    rw [one_div, le_inv_mul_iff₀ hN]
    calc
      _ = ∑ _ : Ω, Real.log C0 := by simp [N]
      _ ≤ _ := sum_le_sum fun i _ => Real.log_le_log hC0 (by linarith [hω i])
  let P := fun c : ℝ => ∏ i, (c - q i)
  have z : P (q ω) = 0 := prod_eq_zero (mem_univ ω) (sub_self _)
  have hc : Continuous P := by unfold P; fun_prop
  have hpos : 0 < C0 ^ N := by positivity
  have hu : ∀ᶠ y in 𝓝 (q ω), P y < C0 ^ N :=
    hc.continuousAt.eventually (gt_mem_nhds (by rwa [z] : P (q ω) < C0^N))
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp hu
  apply lt_of_lt_of_le (show q ω < q ω+δ by linarith)
  apply le_csInf (s := S) ⟨_,hmem⟩
  intro x hx
  have hlt (i) : q i < x := lt_of_le_of_lt (le_ciSup (Finite.bddAbove_range q) i) hx.1
  have hh : C0^N ≤ P x := by
    have hp : ∀ i ∈ univ, 0 < x - q i := fun i _ => sub_pos.mpr (hlt i)
    rw [← Real.log_le_log_iff hpos (prod_pos hp), Real.log_pow, Real.log_prod (fun i h => (hp i h).ne')]
    have h := hx.2
    unfold utility at h
    rwa [one_div, le_inv_mul_iff₀ hN] at h
  by_contra! lt
  apply (not_lt_of_ge hh) (ball ?_)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hlt ω))]
  linarith

theorem solution (n k : ℕ) (hk : k < 2 ^ n) (F : Fin k → TwoClause n)
    (C0 : ℝ) (hC0 : 0 < C0) (ω : Fin n → Bool) (hω : ∀ i, (F i).Sat ω) :
    ((solutions F).card : ℤ) =
      ⌊1 / outcomePrice C0 (boolState F (C0 * (2 ^ n - 1))) ω⌋ := by
  let N := (2:ℝ)^n
  let Q := C0 * (N-1)
  let q := boolState F Q
  have card : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [Fintype.card_fun,N]
  have hN : 0 < N := by unfold N; positivity
  have hQ : 0 ≤ Q := mul_nonneg hC0.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have eq (x) (h : ∀ i, (F i).Sat x) : q x = (k:ℝ) * Q := by
    have e : numSatisfied F x = k := by simp [numSatisfied, h]
    simp [q,boolState,e,mul_comm]
  have hmax (x) : q x ≤ q ω := by
    rw [eq ω hω]
    change Q * (numSatisfied F x:ℝ) ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap F x)) hQ
  let c := cost C0 q
  have hp : 0 < c-q ω := sub_pos.mpr (gap q ω hC0 hmax)
  let a := fun x => (c-q ω)/(c-q x)
  have hlow (x) : (if ∀ i, (F i).Sat x then (1:ℝ) else 0) ≤ a x := by
    split
    · rename_i h
      have he : q x = q ω := (eq x h).trans (eq ω hω).symm
      simp [a,he,div_self hp.ne']
    · exact div_nonneg hp.le (by linarith [hmax x])
  have hhigh (x) : a x < (if ∀ i, (F i).Sat x then (1:ℝ) else 0) + 1/N := by
    split
    · rename_i h
      have he : q x = q ω := (eq x h).trans (eq ω hω).symm
      simp only [a,he,div_self hp.ne']
      exact lt_add_of_pos_right _ (by positivity)
    · rename_i h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have hk' : numSatisfied F x < k := by
        have hs : (univ.filter fun j => (F j).Sat x) ⊂ univ := filter_ssubset.mpr ⟨i,mem_univ _,hi⟩
        simpa [numSatisfied] using card_lt_card hs
      have hN' : 1 < N := by
        unfold N
        exact_mod_cast (show 1 < 2^n by omega)
      have hq' : 0 < Q := mul_pos hC0 (sub_pos.mpr hN')
      have hgap : c-q ω < C0 := by rw [eq ω hω]; exact upperCost (by omega) F hC0 hq'
      have dif : Q ≤ q ω - q x := by
        rw [eq ω hω]
        change Q ≤ _ - Q * (numSatisfied F x:ℝ)
        have hs : (numSatisfied F x:ℝ) + 1 ≤ k := by exact_mod_cast hk'
        nlinarith [mul_le_mul_of_nonneg_right hs hQ]
      rw [zero_add, show a x = (c-q ω)/(c-q x) from rfl, div_lt_div_iff₀ (by linarith) hN]
      have hh := mul_lt_mul_of_pos_right hgap (sub_pos.mpr hN')
      unfold Q at dif
      linarith
  have hs : ∑ x, (if ∀ i, (F i).Sat x then (1:ℝ) else 0) = (solutions F).card := by
    rw [← sum_filter]; simp [solutions]
  have lo : ((solutions F).card:ℝ) ≤ ∑ x, a x := hs ▸ sum_le_sum (fun x _ => hlow x)
  have up := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => hhigh x)
  rw [sum_add_distrib, hs, sum_const, nsmul_eq_mul, card_univ, card, mul_one_div, div_self hN.ne'] at up
  have price : 1 / outcomePrice C0 q ω = ∑ x, a x := by
    unfold outcomePrice
    rw [one_div, inv_div, div_eq_mul_inv, one_div (cost C0 q - q ω), inv_inv, sum_mul]
    apply sum_congr rfl
    intro x _
    unfold a c
    ring
  symm
  change ⌊1 / outcomePrice C0 q ω⌋ = _
  rw [price, Int.floor_eq_iff]
  push_cast
  exact ⟨lo,up⟩
