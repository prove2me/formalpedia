-- Prove2me | solution 1 for LogUtilityMarketMaker.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:52.53076+00:00
-- url     : https://prove2.me/submissions/10a0c1db-2a95-487a-afe7-b987c41c4ec3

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

theorem solution (n k : ℕ) (hk1 : 1 ≤ k) (hk : k < 2 ^ n) (F : Fin k → TwoClause n)
    (C0 : ℝ) (hC0 : 0 < C0) (qty : ℝ) (hqty : 0 < qty) :
    cost C0 (boolState F qty) - (k : ℝ) * qty < C0 := by
  exact upperCost hk1 F hC0 hqty
