-- Prove2me | solution 1 for DynApproxIdx.Main.phase_history_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:06:47.838115+00:00
-- url     : https://prove2.me/submissions/c9065c13-9c60-4b57-bdc1-c648c8ab7e29

import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay

open DynApproxIdx.Main

private theorem edit_length (op : Op) (T : List ℕ) :
    (op.apply T).length ≤ T.length + 1 ∧ T.length ≤ (op.apply T).length + 1 := by
  cases op with
  | ins i x =>
    simp only [Op.apply, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  | del i =>
    simp only [Op.apply]
    exact ⟨(List.length_eraseIdx_le T i).trans (by omega),
      by have := List.le_length_eraseIdx T i; omega⟩
  | qry κ pat => simp [Op.apply]

private theorem prefix_step (k : ℕ) (σ : List Op) (i : ℕ) :
    prefixSize k σ (i+1) ≤ prefixSize k σ i + 1 ∧
    prefixSize k σ i ≤ prefixSize k σ (i+1) + 1 := by
  by_cases hi : i < σ.length
  · have htext : textAt σ (i+1) = σ[i].apply (textAt σ i) := by
      rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
      rfl
    have h := edit_length σ[i] (textAt σ i)
    simp only [prefixSize, htext]; omega
  · have htext : textAt σ (i+1) = textAt σ i := by
      simp [textAt, List.take_of_length_le (show σ.length ≤ i by omega),
        List.take_of_length_le (show σ.length ≤ i+1 by omega)]
    simp [prefixSize, htext]

private theorem prefix_drift (k : ℕ) (σ : List Op) {u v : ℕ} (huv : u ≤ v) :
    prefixSize k σ v ≤ prefixSize k σ u + (v-u) ∧
    prefixSize k σ u ≤ prefixSize k σ v + (v-u) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have step := prefix_step k σ v
    omega

private theorem range_in_phases (k : ℕ) (hk : 1 ≤ k) (σ : List Op) {start pivot i : ℕ}
    (ho : start ≤ pivot) (hp : pivot ≤ start + phaseLength (prefixSize k σ start))
    (h₁ : start ≤ i) (h₂ : i ≤ pivot + phaseLength (prefixSize k σ pivot)) :
    4 * prefixSize k σ i ≤ 9 * prefixSize k σ start ∧
    prefixSize k σ start ≤ 2 * prefixSize k σ i := by
  have two : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have floorSize (r : ℕ) : 2 ≤ prefixSize k σ r := two.trans (le_max_right _ _)
  have := floorSize start
  have := floorSize pivot
  have := floorSize i
  have hsp := prefix_drift k σ ho
  simp only [phaseLength] at hp h₂
  by_cases h : i ≤ pivot
  · have := prefix_drift k σ h₁
    omega
  · have := prefix_drift k σ (show pivot ≤ i by omega)
    omega

theorem solution (k : ℕ) (hk : 1 ≤ k) (σ τ : List Op) (start pivot i : ℕ)
    (h : PhaseHistory k σ start pivot τ) (hstart : start ≤ i)
    (hend : i ≤ pivot + phaseLength (prefixSize k σ pivot)) :
    let s := prefixSize k σ start
    let n := prefixSize k σ i
    RestrictedSeq k s τ ∧ 2 ^ k ≤ s ∧ 4 * n ≤ 9 * s ∧ s ≤ 2 * n := by
  have hbase : 2 ^ k ≤ prefixSize k σ start := le_max_right _ _
  have hscale := range_in_phases k hk σ h.ordered h.nextPhase hstart hend
  refine ⟨⟨h.valid, hbase, ?_, h.inserts, ?_⟩, hbase, hscale⟩
  · have := h.count
    have := h.nextPhase
    have := prefix_drift k σ h.ordered
    have htwo : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simp only [phaseLength] at *
    omega
  · intro l hl hlen
    change prefixSize k σ start ≤ 2 * prefixSize k τ l ∧
      prefixSize k τ l ≤ 3 * prefixSize k σ start
    rcases h.sizes l hl hlen with hpad | ⟨r, hr, hr', hrsize⟩
    · rw [hpad]; omega
    · have := range_in_phases k hk σ h.ordered h.nextPhase hr hr'
      rw [hrsize]; omega
