-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Grid.grid_nash_decode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:28.332388+00:00
-- url     : https://prove2.me/submissions/bf5781f4-b351-4569-9b96-ebb6b40d82ad

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet
import Theorems.hex_0e.hex_d7.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_paths
import Theorems.hex_53.hex_5e.Thm_NetworkEquilibriumCLS_LinearNash_Grid_aux_paths
import Theorems.hex_c8.hex_07.Thm_NetworkEquilibriumCLS_LinearNash_Grid_canon_isPath
import Theorems.hex_cd.hex_7f.Thm_NetworkEquilibriumCLS_LinearNash_network_expected_payoff
open Finset NetworkEquilibriumCLS.LinearNash
namespace NetworkEquilibriumCLS.LinearNash.Grid.ND
theorem slot_dec (N k ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) :
    kindOf N (slot N k ρ j) = k ∧ rowOf N (slot N k ρ j) = ρ ∧ colOf N (slot N k ρ j) = j := by
  have hL : 0 < L N := by omega
  have h1 : ρ * L N + j < L N * L N := by nlinarith
  have hLL : 0 < L N * L N := Nat.mul_pos hL hL
  have e1 : slot N k ρ j = (ρ * L N + j) + k * (L N * L N) := by unfold slot; ring
  unfold kindOf rowOf colOf
  rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_div_right _ _ hLL, Nat.div_eq_of_lt h1]; simp
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    rw [show ρ * L N + j = j + ρ * L N by ring, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]
    simp
  · rw [show ρ * L N + j + k * (L N * L N) = j + (ρ + k * L N) * L N by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem slot_lt (N k ρ j : ℕ) (hk : k < 5) (hρ : ρ < L N) (hj : j < L N) :
    slot N k ρ j < nE N := by
  have h1 : ρ * L N + j < L N * L N := by nlinarith
  unfold slot nE
  have : k * (L N * L N) ≤ 4 * (L N * L N) := Nat.mul_le_mul_right _ (by omega)
  omega
theorem slot_inj (N k ρ j k' ρ' j' : ℕ) (hρ : ρ < L N) (hj : j < L N) (hρ' : ρ' < L N)
    (hj' : j' < L N) (h : slot N k ρ j = slot N k' ρ' j') : k = k' ∧ ρ = ρ' ∧ j = j' := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N k ρ j hρ hj
  obtain ⟨b1, b2, b3⟩ := slot_dec N k' ρ' j' hρ' hj'
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩
theorem isPath_nodup {G : Network} {i : Fin G.players} {es : List (Fin G.edges)}
    (h : IsPath G i es) : es.Nodup := by
  obtain ⟨vs, hnd, hlen, -, -, hstep⟩ := h
  rw [List.nodup_iff_injective_get]
  intro a b hab
  have ha := (hstep a).1
  have hb := (hstep b).1
  simp only [List.get_eq_getElem] at hab
  rw [hab] at ha
  rw [← hb] at ha
  have hva : a.val < vs.length := by omega
  have hvb : b.val < vs.length := by omega
  rw [List.getElem?_eq_getElem hva, List.getElem?_eq_getElem hvb] at ha
  simp only [Option.some.injEq] at ha
  have := (List.Nodup.getElem_inj_iff hnd).1 ha
  exact Fin.ext this
theorem path_first {G : Network} {i : Fin G.players} {es : List (Fin G.edges)}
    (h : IsPath G i es) (e : Fin G.edges) (he : e ∈ es) (hno : ∀ f, G.head f ≠ G.tail e) :
    G.tail e = G.source i := by
  obtain ⟨vs, hnd, hlen, hhd, -, hstep⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  rcases k with _ | k
  · have h0 := (hstep ⟨0, hk⟩).1
    simp only at h0
    rw [List.head?_eq_getElem?] at hhd
    rw [hhd] at h0
    exact (Option.some.inj h0).symm
  · have h1 := (hstep ⟨k + 1, hk⟩).1
    have h2 := (hstep ⟨k, by omega⟩).2
    simp only at h1 h2
    rw [h1] at h2
    exact absurd (Option.some.inj h2).symm (hno _)
theorem path_last {G : Network} {i : Fin G.players} {es : List (Fin G.edges)}
    (h : IsPath G i es) (e : Fin G.edges) (he : e ∈ es) (hno : ∀ f, G.tail f ≠ G.head e) :
    G.head e = G.sink i := by
  obtain ⟨vs, hnd, hlen, -, hlast, hstep⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  by_cases hk2 : k + 1 < es.length
  · have h1 := (hstep ⟨k + 1, hk2⟩).1
    have h2 := (hstep ⟨k, hk⟩).2
    simp only at h1 h2
    rw [h1] at h2
    exact absurd (Option.some.inj h2) (hno _)
  · have h2 := (hstep ⟨k, hk⟩).2
    simp only at h2
    rw [List.getLast?_eq_getElem?, show vs.length - 1 = k + 1 by omega] at hlast
    rw [hlast] at h2
    exact (Option.some.inj h2).symm
theorem headN_ne_sV (N f i : ℕ) (hf : f < nE N) (hi : i < N) : headN N f ≠ sV N i := by
  have hL := L_pos_of N f hf
  have hr := rowOf_lt N f hL
  have hc := colOf_lt N f hL
  unfold headN sV
  simp only
  split_ifs with hv h0 h1 h2 h3
  · have := node_lt N _ _ 1 hr hc (by norm_num); omega
  · unfold slotValid at hv; simp only at hv
    have := node_lt N (rowOf N f) (colOf N f + 1) 0 hr (by omega) (by norm_num)
    unfold hIn; omega
  · unfold slotValid at hv; simp only at hv
    unfold vIn; split_ifs
    · have := node_lt N (rowOf N f + 1) (colOf N f) 1 (by omega) hc (by norm_num); omega
    · have := node_lt N (rowOf N f + 1) (colOf N f) 0 (by omega) hc (by norm_num); omega
  · unfold tV; omega
  · have := node_lt N (rowOf N f) 0 0 hr hL (by norm_num); unfold hIn; omega
  · unfold dummy; omega
theorem tailN_ne_tV (N f i : ℕ) (hf : f < nE N) (hi : i < N) : tailN N f ≠ tV N i := by
  have hL := L_pos_of N f hf
  have hr := rowOf_lt N f hL
  have hc := colOf_lt N f hL
  unfold tailN tV
  simp only
  split_ifs with hv h0 h1 h2 h3
  · have := node_lt N _ _ 0 hr hc (by norm_num); omega
  · unfold hOut; split_ifs
    · have := node_lt N _ _ 0 hr hc (by norm_num); omega
    · have := node_lt N _ _ 1 hr hc (by norm_num); omega
  · unfold vOut; split_ifs
    · have := node_lt N _ _ 0 hr hc (by norm_num); omega
    · have := node_lt N _ _ 1 hr hc (by norm_num); omega
  · unfold vOut; split_ifs
    · have := node_lt N _ _ 0 hr hc (by norm_num); omega
    · have := node_lt N _ _ 1 hr hc (by norm_num); omega
  · unfold sV; have := half_lt N _ hr; omega
  · unfold dummy; omega
theorem auxSrc_lt (N a : ℕ) (ha : a < L N * L N * Kc N) : auxSrc N a < 2 * (L N * L N) := by
  obtain ⟨h1, h2⟩ := aux_slot_lt N a ha
  unfold auxSrc; simp only
  split_ifs
  · unfold hOut; split_ifs
    · exact node_lt _ _ _ 0 h1 h2 (by norm_num)
    · exact node_lt _ _ _ 1 h1 h2 (by norm_num)
  · exact node_lt _ _ _ 0 h1 h2 (by norm_num)
theorem auxDst_lt (N a : ℕ) (ha : a < L N * L N * Kc N) : auxDst N a < 2 * (L N * L N) := by
  obtain ⟨h1, h2⟩ := aux_slot_lt N a ha
  unfold auxDst; simp only
  split_ifs with h3
  · unfold hIn; exact node_lt _ _ _ 0 h1 (by omega) (by norm_num)
  · exact node_lt _ _ _ 0 h1 h2 (by norm_num)
def srcSlot (N r : ℕ) : ℕ := slot N 4 r 0
def dstSlot (N c : ℕ) : ℕ := slot N 3 (L N - 1) c
theorem srcSlot_valid (N r : ℕ) (hr : r < L N) : slotValid N (srcSlot N r) := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N 4 r 0 hr (by omega)
  unfold slotValid srcSlot; simp only; rw [a1, a2, a3]; omega
theorem dstSlot_valid (N c : ℕ) (hc : c < L N) : slotValid N (dstSlot N c) := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N 3 (L N - 1) c (by omega) hc
  unfold slotValid dstSlot; simp only; rw [a1, a2, a3]; omega
theorem tail_srcSlot (N r : ℕ) (hr : r < L N) : tailN N (srcSlot N r) = sV N (r / 2) := by
  have hv := srcSlot_valid N r hr
  obtain ⟨a1, a2, a3⟩ := slot_dec N 4 r 0 hr (by omega)
  unfold tailN; unfold srcSlot at hv ⊢; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem head_dstSlot (N c : ℕ) (hc : c < L N) : headN N (dstSlot N c) = tV N (c / 2) := by
  have hv := dstSlot_valid N c hc
  obtain ⟨a1, a2, a3⟩ := slot_dec N 3 (L N - 1) c (by omega) hc
  unfold headN; unfold dstSlot at hv ⊢; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem src_private {N : ℕ} (G : Coordination N) (r : ℕ) (hr : r < L N)
    (p : Fin (gridNet G).players) (es : List (Fin (gridNet G).edges))
    (hp : IsPath (gridNet G) p es) (hmem : srcSlot N r ∈ es.map Fin.val) : p.val = r / 2 := by
  obtain ⟨e, he, hev⟩ := List.mem_map.1 hmem
  have hN := half_lt N r hr
  have key := path_first hp e he (by
    intro f h
    have := congrArg Fin.val h
    simp only [gridNet] at this
    rw [hev, tail_srcSlot N r hr] at this
    exact headN_ne_sV N f.val (r / 2) f.isLt hN this)
  have := congrArg Fin.val key
  simp only [gridNet] at this
  rw [hev, tail_srcSlot N r hr] at this
  unfold srcN at this
  split_ifs at this with h
  · unfold sV at this; omega
  · have h2 := auxSrc_lt N (p.val - N) (by have := p.isLt; simp only [gridNet] at this; unfold nP at this; omega)
    unfold sV at this; omega
theorem dst_private {N : ℕ} (G : Coordination N) (c : ℕ) (hc : c < L N)
    (p : Fin (gridNet G).players) (es : List (Fin (gridNet G).edges))
    (hp : IsPath (gridNet G) p es) (hmem : dstSlot N c ∈ es.map Fin.val) : p.val = c / 2 := by
  obtain ⟨e, he, hev⟩ := List.mem_map.1 hmem
  have hN := half_lt N c hc
  have key := path_last hp e he (by
    intro f h
    have := congrArg Fin.val h
    simp only [gridNet] at this
    rw [hev, head_dstSlot N c hc] at this
    exact tailN_ne_tV N f.val (c / 2) f.isLt hN this)
  have := congrArg Fin.val key
  simp only [gridNet] at this
  rw [hev, head_dstSlot N c hc] at this
  unfold dstN at this
  split_ifs at this with h
  · unfold tV at this; omega
  · have h2 := auxDst_lt N (p.val - N) (by have := p.isLt; simp only [gridNet] at this; unfold nP at this; omega)
    unfold tV at this; omega
theorem wUp_bounds {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r r' : ℕ) :
    0 ≤ wUp G r r' ∧ wUp G r r' ≤ 1 := by
  unfold wUp
  split_ifs with h1 h2
  · have := hG ⟨r / 2, by omega⟩ ⟨r' / 2, h1.2⟩ (by simp [Fin.lt_def]; exact h1.1) h2
      (decide (r % 2 = 1)) (decide (r' % 2 = 1))
    constructor <;> linarith [this.1, this.2]
  · simp
  · simp
theorem wUp_zero (N : ℕ) (G : Coordination N) (r r' : ℕ) (h : ¬ r / 2 < r' / 2) :
    wUp G r r' = 0 := by
  unfold wUp; rw [dif_neg (by tauto)]
theorem wgt_nonneg {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r r' : ℕ) :
    0 ≤ wgt G r r' := by
  unfold wgt; linarith [(wUp_bounds G hG r r').1, (wUp_bounds G hG r' r).1]
theorem wgt_le_one {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r r' : ℕ) :
    wgt G r r' ≤ 1 := by
  unfold wgt
  by_cases h : r / 2 < r' / 2
  · rw [wUp_zero N G r' r (by omega)]; linarith [(wUp_bounds G hG r r').2]
  · rw [wUp_zero N G r r' h]; linarith [(wUp_bounds G hG r' r).2]
theorem wgt_same (N : ℕ) (G : Coordination N) (r r' : ℕ) (h : r / 2 = r' / 2) :
    wgt G r r' = 0 := by
  unfold wgt; rw [wUp_zero N G r r' (by omega), wUp_zero N G r' r (by omega)]; simp
theorem wgt_symm (N : ℕ) (G : Coordination N) (r r' : ℕ) : wgt G r r' = wgt G r' r := by
  unfold wgt; ring
theorem Wr_le {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r : ℕ) :
    Wr G r ≤ L N := by
  unfold Wr
  calc ∑ r' ∈ range (L N), wgt G r r' ≤ ∑ r' ∈ range (L N), (1 : ℚ) :=
        sum_le_sum fun r' _ => wgt_le_one G hG r r'
    _ = L N := by simp
theorem Wr_nonneg {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r : ℕ) :
    0 ≤ Wr G r := sum_nonneg fun r' _ => wgt_nonneg G hG r r'
theorem alpha_src {N : ℕ} (G : Coordination N) (r : ℕ) (hr : r < L N) :
    alphaQ G (srcSlot N r) = (srcBase N r : ℚ) + L N - Wr G r := by
  have hv := srcSlot_valid N r hr
  obtain ⟨a1, a2, a3⟩ := slot_dec N 4 r 0 hr (by omega)
  unfold alphaQ; unfold srcSlot at hv ⊢; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem alpha_dst {N : ℕ} (G : Coordination N) (c : ℕ) (hc : c < L N) :
    alphaQ G (dstSlot N c) = (dstCost N c : ℚ) := by
  have hv := dstSlot_valid N c hc
  obtain ⟨a1, a2, a3⟩ := slot_dec N 3 (L N - 1) c (by omega) hc
  unfold alphaQ; unfold dstSlot at hv ⊢; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem alpha_h {N : ℕ} (G : Coordination N) (ρ c : ℕ) (hρ : ρ < L N) (hc : c + 1 ≤ ρ) :
    alphaQ G (slot N 1 ρ c) = (hRow N ρ : ℚ) / (Kc N + 1) := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N 1 ρ c hρ (by omega)
  have hv : slotValid N (slot N 1 ρ c) := by
    unfold slotValid; simp only; rw [a1, a2, a3]; omega
  unfold alphaQ; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem alpha_v {N : ℕ} (G : Coordination N) (ρ c : ℕ) (hρ : ρ + 1 < L N) (hc : c ≤ ρ) :
    alphaQ G (slot N 2 ρ c) = 0 := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N 2 ρ c (by omega) (by omega)
  unfold alphaQ; simp only [a1, a2, a3]; split_ifs <;> simp_all
theorem alpha_sh {N : ℕ} (G : Coordination N) (ρ c : ℕ) (hρ : ρ < L N) (hs : isShared N ρ c) :
    alphaQ G (slot N 0 ρ c) = wgt G ρ c := by
  obtain ⟨a1, a2, a3⟩ := slot_dec N 0 ρ c hρ (by unfold isShared at hs; omega)
  have hv : slotValid N (slot N 0 ρ c) := by
    unfold slotValid; simp only; rw [a1, a2, a3]; exact Or.inl ⟨rfl, hs⟩
  unfold alphaQ; simp only [a1, a2, a3, if_pos hv]; norm_num
theorem alpha_nonneg {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (e : ℕ) :
    0 ≤ alphaQ G e := by
  unfold alphaQ; simp only
  split_ifs
  · exact wgt_nonneg G hG _ _
  · positivity
  · exact le_refl _
  · positivity
  · have := Wr_le G hG (rowOf N e); have : (0 : ℚ) ≤ srcBase N (rowOf N e) := by positivity
    linarith
  · exact le_refl _
theorem base_le {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (e : ℕ) (Λ : ℝ)
    (h0 : 0 ≤ Λ) (hK : slotValid N e → kindOf N e = 1 → (Kc N : ℝ) ≤ Λ) :
    (baseCost G e : ℝ) ≤ (alphaQ G e : ℝ) * (1 + Λ) := by
  have ha : (0 : ℝ) ≤ alphaQ G e := by exact_mod_cast alpha_nonneg G hG e
  have hle : (alphaQ G e : ℝ) ≤ (alphaQ G e : ℝ) * (1 + Λ) := by nlinarith
  unfold baseCost; simp only
  split_ifs with hv h1 h3 h4
  · have hK' := hK hv h1
    have : alphaQ G e = (hRow N (rowOf N e) : ℚ) / (Kc N + 1) := by
      unfold alphaQ; simp only [if_pos hv, h1]; norm_num
    rw [this]; push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hRow N (rowOf N e) := by positivity
    nlinarith
  · have : alphaQ G e = (dstCost N (colOf N e) : ℚ) := by
      unfold alphaQ; simp only [if_pos hv, h3]; norm_num
    rw [← this]; exact hle
  · have : alphaQ G e = (srcBase N (rowOf N e) : ℚ) + L N - Wr G (rowOf N e) := by
      unfold alphaQ; simp only [if_pos hv, h4]; norm_num
    rw [← this]; exact hle
  · simp only [Rat.cast_zero]; nlinarith
  · simp only [Rat.cast_zero]; nlinarith
theorem mem_canonSlots (N r n : ℕ) : n ∈ canonSlots N r ↔
    n = srcSlot N r ∨ (∃ j < r, isShared N r j ∧ n = slot N 0 r j) ∨ (∃ j < r, n = slot N 1 r j) ∨
    (∃ t < L N - r, isShared N (r + t) r ∧ n = slot N 0 (r + t) r) ∨
    (∃ t < L N - r, n = if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r) := by
  unfold canonSlots srcSlot
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((h | ⟨j, hj, h⟩) | ⟨t, ht, h⟩)
    · exact Or.inl h
    · rcases h with h | h
      · split_ifs at h with hs
        · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨j, hj, hs, h⟩)
        · simp at h
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))
    · rcases h with h | h
      · split_ifs at h with hs
        · simp only [List.mem_singleton] at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, hs, h⟩)))
        · simp at h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩)))
  · rintro (h | ⟨j, hj, hs, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, hs, h⟩ | ⟨t, ht, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inl (by rw [if_pos hs]; simp [h])⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr h⟩)
    · exact Or.inr ⟨t, ht, Or.inl (by rw [if_pos hs]; simp [h])⟩
    · exact Or.inr ⟨t, ht, Or.inr h⟩
theorem canonSlots_lt (N r : ℕ) (hr : r < L N) : ∀ n ∈ canonSlots N r, n < nE N := by
  intro n hn
  rcases (mem_canonSlots N r n).1 hn with h | ⟨j, hj, -, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, -, h⟩ | ⟨t, ht, h⟩
  · rw [h]; exact slot_lt N 4 r 0 (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 0 r j (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 1 r j (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 0 (r + t) r (by norm_num) (by omega) hr
  · rw [h]; split_ifs
    · exact slot_lt N 2 (r + t) r (by norm_num) (by omega) hr
    · exact slot_lt N 3 (r + t) r (by norm_num) (by omega) hr
theorem mem_canonSet {N : ℕ} (G : Coordination N) (r : ℕ) (e : Fin (gridNet G).edges) :
    e ∈ canonSet G r ↔ e.val ∈ canonSlots N r := by
  unfold canonSet canonPath
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    split_ifs at h with h'
    · simp only [Option.some.injEq] at h; rw [← h]; exact hn
  · intro h
    refine ⟨e.val, h, ?_⟩
    have he : e.val < nE N := e.isLt
    rw [dif_pos he]
theorem slot_mem_canon (N k ρ c r : ℕ) (hk : k ≤ 1) (hρ : ρ < L N) (hc : c < L N) (hr : r < L N)
    (h : slot N k ρ c ∈ canonSlots N r) :
    (k = 0 ∧ ((ρ = r ∧ c < r) ∨ (c = r ∧ r ≤ ρ))) ∨ (k = 1 ∧ ρ = r ∧ c < r) := by
  rcases (mem_canonSlots N r _).1 h with h | ⟨j, hj, -, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, -, h⟩ | ⟨t, ht, h⟩
  · have := slot_inj N k ρ c 4 r 0 hρ hc hr (by omega) h; omega
  · have := slot_inj N k ρ c 0 r j hρ hc hr (by omega) h; omega
  · have := slot_inj N k ρ c 1 r j hρ hc hr (by omega) h; omega
  · have := slot_inj N k ρ c 0 (r + t) r hρ hc (by omega) hr h; omega
  · split_ifs at h
    · have := slot_inj N k ρ c 2 (r + t) r hρ hc (by omega) hr h; omega
    · have := slot_inj N k ρ c 3 (r + t) r hρ hc (by omega) hr h; omega
theorem src_mem_canon (N r r' : ℕ) (hr : r < L N) (hr' : r' < L N)
    (h : srcSlot N r ∈ canonSlots N r') : r = r' := by
  unfold srcSlot at h
  rcases (mem_canonSlots N r' _).1 h with h | ⟨j, hj, -, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, -, h⟩ | ⟨t, ht, h⟩
  · unfold srcSlot at h; have := slot_inj N 4 r 0 4 r' 0 hr (by omega) hr' (by omega) h; omega
  · have := slot_inj N 4 r 0 0 r' j hr (by omega) hr' (by omega) h; omega
  · have := slot_inj N 4 r 0 1 r' j hr (by omega) hr' (by omega) h; omega
  · have := slot_inj N 4 r 0 0 (r' + t) r' hr (by omega) (by omega) hr' h; omega
  · split_ifs at h
    · have := slot_inj N 4 r 0 2 (r' + t) r' hr (by omega) (by omega) hr' h; omega
    · have := slot_inj N 4 r 0 3 (r' + t) r' hr (by omega) (by omega) hr' h; omega
theorem src_in_canon (N r : ℕ) : srcSlot N r ∈ canonSlots N r :=
  (mem_canonSlots N r _).2 (Or.inl rfl)
theorem sh_in_canon (N ρ c r : ℕ) (hρ : ρ < L N) (hs : isShared N ρ c) (hr : r = ρ ∨ r = c) :
    slot N 0 ρ c ∈ canonSlots N r := by
  unfold isShared at hs
  rw [mem_canonSlots]
  rcases hr with rfl | rfl
  · exact Or.inr (Or.inl ⟨c, hs.1, ⟨hs.1, hs.2⟩, rfl⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ - r, by omega, ?_, ?_⟩)))
    · rw [show r + (ρ - r) = ρ by omega]; exact ⟨hs.1, hs.2⟩
    · rw [show r + (ρ - r) = ρ by omega]
def shSlot (N r r' : ℕ) : ℕ := if r' < r then slot N 0 r r' else slot N 0 r' r
theorem sum_flatMap_range {β : Type} (n : ℕ) (g : ℕ → List β) (F : β → ℝ) :
    (((List.range n).flatMap g).map F).sum = ∑ j ∈ range n, ((g j).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp
theorem canon_expand {N : ℕ} (G : Coordination N) (r : ℕ) (hr : r < L N) (Λ : ℕ → ℝ) :
    ((canonSlots N r).map (fun n => (alphaQ G n : ℝ) * (1 + Λ n))).sum =
      (((srcBase N r : ℚ) + L N - Wr G r : ℚ) : ℝ) * (1 + Λ (srcSlot N r)) +
      ∑ j ∈ range r, ((hRow N r : ℝ) / (Kc N + 1)) * (1 + Λ (slot N 1 r j)) +
      ∑ r' ∈ range (L N), (wgt G r r' : ℝ) * (1 + Λ (shSlot N r r')) +
      (dstCost N r : ℝ) * (1 + Λ (dstSlot N r)) := by
  have hsplit : L N = r + (L N - r) := by omega
  have hA : ∀ j ∈ range r,
      (((if isShared N r j then [slot N 0 r j] else []) ++ [slot N 1 r j]).map
        (fun n => (alphaQ G n : ℝ) * (1 + Λ n))).sum =
      (wgt G r j : ℝ) * (1 + Λ (shSlot N r j)) +
        ((hRow N r : ℝ) / (Kc N + 1)) * (1 + Λ (slot N 1 r j)) := by
    intro j hj
    rw [mem_range] at hj
    rw [List.map_append, List.sum_append]
    have hsh : shSlot N r j = slot N 0 r j := by unfold shSlot; rw [if_pos hj]
    congr 1
    · split_ifs with hs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [alpha_sh G r j hr hs, hsh]
      · unfold isShared at hs
        rw [wgt_same N G r j (by omega)]; simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [alpha_h G r j hr (by omega)]; push_cast; ring
  have hB : ∀ t ∈ range (L N - r),
      (((if isShared N (r + t) r then [slot N 0 (r + t) r] else []) ++
        [if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r]).map
        (fun n => (alphaQ G n : ℝ) * (1 + Λ n))).sum =
      (wgt G r (r + t) : ℝ) * (1 + Λ (shSlot N r (r + t))) +
        (if t = L N - r - 1 then (dstCost N r : ℝ) * (1 + Λ (dstSlot N r)) else 0) := by
    intro t ht
    rw [mem_range] at ht
    rw [List.map_append, List.sum_append]
    have hsh : shSlot N r (r + t) = slot N 0 (r + t) r := by unfold shSlot; rw [if_neg (by omega)]
    congr 1
    · split_ifs with hs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [alpha_sh G (r + t) r (by omega) hs, hsh, wgt_symm N G r (r + t)]
      · unfold isShared at hs
        rw [wgt_same N G r (r + t) (by omega)]; simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      split_ifs with h1 h2 h2
      · omega
      · rw [alpha_v G (r + t) r h1 (by omega)]; simp
      · have : slot N 3 (r + t) r = dstSlot N r := by
          unfold dstSlot; rw [show r + t = L N - 1 by omega]
        rw [this, alpha_dst G r hr]; push_cast; ring
      · omega
  unfold canonSlots
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_flatMap_range,
    sum_flatMap_range, sum_congr rfl hA, sum_congr rfl hB, sum_add_distrib, sum_add_distrib,
    Finset.sum_ite_eq' (range (L N - r)) (L N - r - 1), if_pos (by rw [mem_range]; omega)]
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  rw [← hsplit]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show slot N 4 r 0 = srcSlot N r from rfl, alpha_src G r hr]
  ring
theorem sum_range_double (n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (2 * n), f r = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring
theorem wUp_of {N : ℕ} (G : Coordination N) (r r' : ℕ) (i j : Fin N) (hi : r / 2 = i.val)
    (hj : r' / 2 = j.val) :
    wUp G r r' = if i < j ∧ G.edge i j = true then
      1 - G.payoff i j (decide (r % 2 = 1)) (decide (r' % 2 = 1)) else 0 := by
  unfold wUp
  by_cases h : r / 2 < r' / 2 ∧ r' / 2 < N
  · rw [dif_pos h]
    have e1 : (⟨r / 2, by omega⟩ : Fin N) = i := Fin.ext hi
    have e2 : (⟨r' / 2, h.2⟩ : Fin N) = j := Fin.ext hj
    rw [e1, e2]
    have hij : i < j := by rw [Fin.lt_def]; omega
    by_cases he : G.edge i j = true
    · simp [he, hij]
    · simp [he]
  · rw [dif_neg h]
    have : ¬ i < j := by rw [Fin.lt_def]; have := j.isLt; omega
    simp [this]
def piL {N : ℕ} (x : Fin N → ℝ) (r : ℕ) : ℝ :=
  if h : r / 2 < N then (if r % 2 = 1 then x ⟨r / 2, h⟩ else 1 - x ⟨r / 2, h⟩) else 0
theorem coord_identity {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i : Fin N) (β : Bool) :
    ∑ r' ∈ range (L N), (wgt G (2 * i.val + β.toNat) r' : ℝ) * piL x r' =
      (∑ j ∈ univ.filter (fun j => i < j ∧ G.edge i j = true), (1 : ℝ)) +
      (∑ j ∈ univ.filter (fun j => j < i ∧ G.edge j i = true), (1 : ℝ)) -
      coordinationUtility G (Function.update x i (if β then 1 else 0)) i := by
  set v : ℝ := if β then 1 else 0 with hv
  have hb : decide ((2 * i.val + β.toNat) % 2 = 1) = β := by cases β <;> simp
  have hi : (2 * i.val + β.toNat) / 2 = i.val := by cases β <;> simp <;> omega
  unfold L
  rw [sum_range_double, ← Fin.sum_univ_eq_sum_range
    (fun j => (wgt G (2 * i.val + β.toNat) (2 * j) : ℝ) * piL x (2 * j) +
      (wgt G (2 * i.val + β.toNat) (2 * j + 1) : ℝ) * piL x (2 * j + 1)) N]
  unfold coordinationUtility
  rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj0 : (2 * j.val) / 2 = j.val := by omega
  have hj1 : (2 * j.val + 1) / 2 = j.val := by omega
  have p0 : piL x (2 * j.val) = 1 - x j := by
    unfold piL; rw [dif_pos (by omega)]; rw [if_neg (by omega)]; congr 2; exact Fin.ext hj0
  have p1 : piL x (2 * j.val + 1) = x j := by
    unfold piL; rw [dif_pos (by omega)]; rw [if_pos (by omega)]; congr 1; exact Fin.ext hj1
  rw [p0, p1]
  unfold wgt
  rw [wUp_of G _ _ i j hi hj0, wUp_of G _ _ j i hj0 hi, wUp_of G _ _ i j hi hj1,
    wUp_of G _ _ j i hj1 hi, hb]
  have d0 : decide (2 * j.val % 2 = 1) = false := by simp
  have d1 : decide ((2 * j.val + 1) % 2 = 1) = true := by simp
  rw [d0, d1]
  unfold edgeExpectation
  rcases lt_trichotomy i j with h | h | h
  · have hne : j ≠ i := ne_of_gt h
    have h2 : ¬ j < i := not_lt.2 h.le
    simp only [Function.update_self, Function.update_of_ne hne, h, h2, true_and, false_and,
      if_false]
    by_cases he : G.edge i j = true
    · simp only [he, if_true]; push_cast
      cases β <;> simp [hv] <;> ring
    · simp [he]
  · subst h; simp
  · have hne : j ≠ i := ne_of_lt h
    have h2 : ¬ i < j := not_lt.2 h.le
    simp only [Function.update_self, Function.update_of_ne hne, h, h2, true_and, false_and,
      if_false]
    by_cases he : G.edge j i = true
    · simp only [he, if_true]; push_cast
      cases β <;> simp [hv] <;> ring
    · simp [he]
noncomputable def gload (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (j : Fin G0.players)
    (e : Fin G0.edges) : ℝ :=
  ∑ Q : PathAction G0 j, if e ∈ Q.val then σ j Q else 0
noncomputable def ld (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (p : Fin G0.players)
    (e : Fin G0.edges) : ℝ :=
  ∑ j ∈ univ.erase p, gload G0 σ j e
noncomputable def cost (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (p : Fin G0.players)
    (S : Finset (Fin G0.edges)) : ℝ :=
  ∑ e ∈ S, (G0.alpha e : ℝ) * (1 + ld G0 σ p e)
theorem gload_nonneg (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (hσ : AGT.IsMixedProfile σ)
    (j : Fin G0.players) (e : Fin G0.edges) : 0 ≤ gload G0 σ j e :=
  sum_nonneg fun Q _ => by split_ifs; exacts [(hσ j).1 Q, le_refl _]
theorem gload_le_one (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (hσ : AGT.IsMixedProfile σ)
    (j : Fin G0.players) (e : Fin G0.edges) : gload G0 σ j e ≤ 1 := by
  rw [← (hσ j).2]
  exact sum_le_sum fun Q _ => by split_ifs; exacts [le_refl _, (hσ j).1 Q]
theorem ld_nonneg (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (hσ : AGT.IsMixedProfile σ)
    (p : Fin G0.players) (e : Fin G0.edges) : 0 ≤ ld G0 σ p e :=
  sum_nonneg fun j _ => gload_nonneg G0 σ hσ j e
theorem nash_ineq (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (hN : NetworkNash G0 σ)
    (p : Fin G0.players) (P' : PathAction G0 p) :
    ∑ P, σ p P * cost G0 σ p P.val ≤ cost G0 σ p P'.val := by
  have hσ := hN.1
  set δ : PathAction G0 p → ℝ := fun S => if S = P' then 1 else 0 with hδdef
  have hδ : AGT.IsMixedProfile (Function.update σ p δ) := by
    intro j
    by_cases hj : j = p
    · subst hj
      rw [Function.update_self]
      refine ⟨fun S => ?_, ?_⟩
      · simp only [hδdef]; split_ifs <;> norm_num
      · simp [hδdef]
    · rw [Function.update_of_ne hj]; exact hσ j
  have h1 := hN.2 p P'
  rw [network_expected_payoff G0 _ hδ p, network_expected_payoff G0 σ hσ p] at h1
  have hsame : ∀ e : Fin G0.edges,
      (∑ j ∈ univ.erase p, ∑ Q : PathAction G0 j,
        if e ∈ Q.val then Function.update σ p δ j Q else 0) = ld G0 σ p e := by
    intro e
    unfold ld gload
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hsame, Function.update_self] at h1
  have h2 : ∑ P : PathAction G0 p, δ P * ∑ e ∈ P.val, (G0.alpha e : ℝ) * (1 + ld G0 σ p e) =
      cost G0 σ p P'.val := by
    rw [Finset.sum_eq_single P']
    · simp [hδdef, cost]
    · intro b _ hb; simp [hδdef, hb]
    · simp
  rw [h2] at h1
  have hsame' : ∀ e : Fin G0.edges,
      (∑ j ∈ univ.erase p, ∑ Q : PathAction G0 j, if e ∈ Q.val then σ j Q else 0) =
        ld G0 σ p e := fun e => rfl
  simp only [hsame'] at h1
  unfold cost at h1 ⊢
  linarith
theorem zero_of_worse (G0 : Network) (σ : ∀ p, PathAction G0 p → ℝ) (hN : NetworkNash G0 σ)
    (p : Fin G0.players) (P Q : PathAction G0 p)
    (hlt : cost G0 σ p Q.val < cost G0 σ p P.val) : σ p P = 0 := by
  have hσ := hN.1
  set m := ∑ R, σ p R * cost G0 σ p R.val
  have hm : ∀ R : PathAction G0 p, m ≤ cost G0 σ p R.val := nash_ineq G0 σ hN p
  have hsum : ∑ R, σ p R * (cost G0 σ p R.val - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, (hσ p).2, one_mul]; ring
  have hterm : σ p P * (cost G0 σ p P.val - m) ≤ ∑ R, σ p R * (cost G0 σ p R.val - m) :=
    Finset.single_le_sum (f := fun R => σ p R * (cost G0 σ p R.val - m))
      (fun R _ => mul_nonneg ((hσ p).1 R) (by linarith [hm R])) (mem_univ P)
  rw [hsum] at hterm
  have hpos : 0 < cost G0 σ p P.val - m := by linarith [hm Q]
  have := (hσ p).1 P
  have : σ p P * (cost G0 σ p P.val - m) ≥ 0 := mul_nonneg this hpos.le
  nlinarith
theorem foldl_add (l : List (List ℕ × ℚ)) (c : ℝ) :
    l.foldl (fun s en => s + (en.2 : ℝ)) c = c + (((l.map Prod.snd).sum : ℚ) : ℝ) := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp; ring
theorem sparse_eq (G0 : Network) (a : SparseAnswer G0) (p : Fin G0.players) (P : PathAction G0 p) :
    sparseProfile G0 a p P =
      ((((a p).filter (fun en => listEdgeSet G0 en.1 = P.val)).map Prod.snd).sum : ℚ) := by
  unfold sparseProfile; rw [foldl_add]; simp
theorem slot_recon (N e : ℕ) : e = slot N (kindOf N e) (rowOf N e) (colOf N e) := by
  unfold slot kindOf rowOf colOf
  have h1 := Nat.div_add_mod e (L N * L N)
  have h2 := Nat.div_add_mod (e % (L N * L N)) (L N)
  have h3 : e % (L N * L N) % L N = e % L N := Nat.mod_mod_of_dvd e (Dvd.intro_left _ rfl)
  rw [h3] at h2
  nth_rewrite 1 [← h1]
  nth_rewrite 1 [← h2]
  ring
def auxList (N p : ℕ) : List ℕ :=
  if (p - N) / Kc N % L N + 1 ≤ (p - N) / Kc N / L N then
    [slot N 1 ((p - N) / Kc N / L N) ((p - N) / Kc N % L N)] else []
theorem aux_action {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (p : Fin (gridNet G).players)
    (hp : N ≤ p.val) (Q : PathAction (gridNet G) p) :
    Q.val = univ.filter (fun e => e.val ∈ auxList N p.val) := by
  obtain ⟨es, hes, hQ⟩ := Q.property
  have h := aux_paths N hN0 G p hp es hes
  rw [← hQ]
  ext e
  simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
  unfold auxList
  rw [← h]
  constructor
  · intro he; exact List.mem_map_of_mem he
  · intro he
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 he
    rw [← Fin.ext hfe]; exact hf
theorem gload_aux {N : ℕ} (hN0 : 0 < N) (G : Coordination N)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hσ : AGT.IsMixedProfile σ)
    (p : Fin (gridNet G).players) (hp : N ≤ p.val) (e : Fin (gridNet G).edges) :
    gload (gridNet G) σ p e = if e.val ∈ auxList N p.val then 1 else 0 := by
  unfold gload
  simp_rw [aux_action hN0 G p hp, mem_filter, mem_univ, true_and]
  split_ifs with h
  · exact (hσ p).2
  · simp
theorem aux_slot_bounds (N x : ℕ) (hx : x < nP N) (hN : N ≤ x) :
    (x - N) / Kc N / L N < L N ∧ (x - N) / Kc N % L N < L N :=
  aux_slot_lt N (x - N) (by unfold nP at hx; omega)
theorem auxList_kind (N x k ρ c : ℕ) (hx : x < nP N) (hN : N ≤ x) (hρ : ρ < L N) (hc : c < L N)
    (h : slot N k ρ c ∈ auxList N x) : k = 1 := by
  obtain ⟨b1, b2⟩ := aux_slot_bounds N x hx hN
  unfold auxList at h
  split_ifs at h
  · rw [List.mem_singleton] at h
    exact (slot_inj N k ρ c 1 _ _ hρ hc b1 b2 h).1
  · simp at h
theorem auxList_h (N a ρ c : ℕ) (ha : a < L N * L N * Kc N) (hρ : ρ < L N) (hc : c + 1 ≤ ρ) :
    slot N 1 ρ c ∈ auxList N (N + a) ↔ a / Kc N = ρ * L N + c := by
  obtain ⟨b1, b2⟩ := aux_slot_lt N a ha
  have hL : 0 < L N := by omega
  unfold auxList
  rw [show N + a - N = a by omega]
  constructor
  · intro h
    split_ifs at h
    · rw [List.mem_singleton] at h
      obtain ⟨-, e1, e2⟩ := slot_inj N 1 ρ c 1 _ _ hρ (by omega) b1 b2 h
      rw [e1, e2, mul_comm, Nat.div_add_mod]
    · simp at h
  · intro h
    have e1 : a / Kc N / L N = ρ := by
      rw [h, show ρ * L N + c = c + ρ * L N by ring, Nat.add_mul_div_right _ _ hL,
        Nat.div_eq_of_lt (by omega)]; simp
    have e2 : a / Kc N % L N = c := by
      rw [h, show ρ * L N + c = c + ρ * L N by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2, if_pos hc]; simp
theorem count_div (M K s : ℕ) (hK : 0 < K) (hs : (s + 1) * K ≤ M) :
    ∑ a ∈ range M, (if a / K = s then (1 : ℝ) else 0) = K := by
  rw [sum_boole]
  have : (range M).filter (fun a => a / K = s) = Ico (s * K) (s * K + K) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    have i1 := Nat.le_div_iff_mul_le hK (x := s) (y := a)
    have i2 := Nat.div_lt_iff_lt_mul hK (x := a) (y := s + 1)
    rw [add_mul, one_mul] at i2 hs
    constructor
    · rintro ⟨-, h⟩; constructor <;> omega
    · rintro ⟨h1, h2⟩; refine ⟨by omega, ?_⟩; omega
  rw [this]; simp
noncomputable def auxCount {N : ℕ} (G : Coordination N) (e : Fin (gridNet G).edges) : ℝ :=
  ∑ j : Fin (gridNet G).players, if ¬ j.val < N ∧ e.val ∈ auxList N j.val then (1 : ℝ) else 0
theorem auxCount_h {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (e : Fin (gridNet G).edges)
    (ρ c : ℕ) (hρ : ρ < L N) (hc : c + 1 ≤ ρ) (he : e.val = slot N 1 ρ c) :
    auxCount G e = Kc N := by
  unfold auxCount
  have hK : 0 < Kc N := by unfold Kc; positivity
  rw [Fin.sum_univ_eq_sum_range (fun x => if ¬ x < N ∧ e.val ∈ auxList N x then (1 : ℝ) else 0)]
  show ∑ x ∈ range (nP N), _ = _
  unfold nP
  rw [Finset.sum_range_add]
  have z : ∑ x ∈ range N, (if ¬ x < N ∧ e.val ∈ auxList N x then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun x hx => by rw [mem_range] at hx; simp [hx]
  rw [z, zero_add, he]
  have hs : ∀ a ∈ range (L N * L N * Kc N),
      (if ¬ N + a < N ∧ slot N 1 ρ c ∈ auxList N (N + a) then (1 : ℝ) else 0) =
        if a / Kc N = ρ * L N + c then 1 else 0 := by
    intro a ha
    rw [mem_range] at ha
    by_cases h : a / Kc N = ρ * L N + c
    · have := (auxList_h N a ρ c ha hρ hc).2 h; simp [this, h]
    · have := mt (auxList_h N a ρ c ha hρ hc).1 h; simp [this, h]
  rw [sum_congr rfl hs, count_div _ _ _ hK]
  have : ρ * L N + c + 1 ≤ L N * L N := by nlinarith
  calc (ρ * L N + c + 1) * Kc N ≤ (L N * L N) * Kc N := Nat.mul_le_mul_right _ this
    _ = _ := rfl
theorem auxCount_other {N : ℕ} (G : Coordination N) (e : Fin (gridNet G).edges)
    (k ρ c : ℕ) (hk : k ≠ 1) (hρ : ρ < L N) (hc : c < L N) (he : e.val = slot N k ρ c) :
    auxCount G e = 0 := by
  unfold auxCount
  refine sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [he] at h2
  exact hk (auxList_kind N j.val k ρ c j.isLt (by omega) hρ hc h2)
noncomputable def origSum {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (p : Fin (gridNet G).players) (e : Fin (gridNet G).edges) : ℝ :=
  ∑ j ∈ (univ.erase p).filter (fun j => j.val < N), gload (gridNet G) σ j e
theorem ld_split {N : ℕ} (hN0 : 0 < N) (G : Coordination N)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hσ : AGT.IsMixedProfile σ)
    (p : Fin (gridNet G).players) (hp : p.val < N) (e : Fin (gridNet G).edges) :
    ld (gridNet G) σ p e = origSum G σ p e + auxCount G e := by
  unfold ld origSum auxCount
  rw [← sum_filter_add_sum_filter_not (univ.erase p) (fun j => j.val < N)]
  congr 1
  rw [sum_filter]
  rw [← Finset.sum_erase_add _ _ (mem_univ p)]
  rw [if_neg (by simp [hp]), add_zero]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < N
  · simp [hj]
  · rw [if_pos hj, gload_aux hN0 G σ hσ j (by omega)]
    by_cases hm : e.val ∈ auxList N j.val <;> simp [hm, hj]
theorem origSum_nonneg {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (hσ : AGT.IsMixedProfile σ) (p : Fin (gridNet G).players) (e : Fin (gridNet G).edges) :
    0 ≤ origSum G σ p e :=
  sum_nonneg fun j _ => gload_nonneg _ σ hσ j e
theorem origSum_le {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (hσ : AGT.IsMixedProfile σ) (p : Fin (gridNet G).players) (e : Fin (gridNet G).edges) :
    origSum G σ p e ≤ N := by
  unfold origSum
  calc ∑ j ∈ (univ.erase p).filter (fun j => j.val < N), gload (gridNet G) σ j e
      ≤ ∑ j ∈ (univ.erase p).filter (fun j => j.val < N), (1 : ℝ) :=
        sum_le_sum fun j _ => gload_le_one _ σ hσ j e
    _ ≤ ∑ j : Fin (gridNet G).players, if j.val < N then (1 : ℝ) else 0 := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => by simp at hj ⊢; exact hj.2)
          (fun _ _ _ => by norm_num)
    _ = N := by
        rw [Fin.sum_univ_eq_sum_range (fun x => if x < N then (1 : ℝ) else 0)]
        show ∑ x ∈ range (nP N), _ = _
        unfold nP
        rw [Finset.sum_range_add]
        have z : ∑ x ∈ range (L N * L N * Kc N), (if N + x < N then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun x _ => by simp
        rw [z, add_zero, sum_congr rfl (fun x hx => by rw [if_pos (mem_range.1 hx)])]
        simp
def Cact {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (i : Fin N) (b : ℕ) (hb : b < 2) :
    PathAction (gridNet G) (origPlayer G i) :=
  ⟨canonSet G (2 * i.val + b), ⟨canonPath G (2 * i.val + b), canon_isPath N hN0 G i b hb, rfl⟩⟩
theorem filterMap_sum (M : ℕ) (F : Fin M → ℝ) (l : List ℕ) :
    ((l.filterMap (fun e => if h : e < M then some (⟨e, h⟩ : Fin M) else none)).map F).sum =
      (l.map (fun n => if h : n < M then F ⟨n, h⟩ else 0)).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    by_cases h : n < M
    · simp [List.filterMap_cons, h, ih]
    · simp [List.filterMap_cons, h, ih]
theorem sum_canonSet {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (i : Fin N) (b : ℕ) (hb : b < 2)
    (F : Fin (gridNet G).edges → ℝ) :
    ∑ e ∈ canonSet G (2 * i.val + b), F e =
      ((canonSlots N (2 * i.val + b)).map
        (fun n => if h : n < nE N then F ⟨n, h⟩ else 0)).sum := by
  have hnd := isPath_nodup (canon_isPath N hN0 G i b hb)
  unfold canonSet
  rw [List.sum_toFinset _ hnd]
  unfold canonPath
  exact filterMap_sum (nE N) F _
theorem ld_src {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (i : Fin N) (r : ℕ) (hr : r < L N) (hri : r / 2 = i.val) (h : srcSlot N r < nE N) :
    ld (gridNet G) σ (origPlayer G i) ⟨srcSlot N r, h⟩ = 0 := by
  unfold ld gload
  refine sum_eq_zero fun j hj => sum_eq_zero fun Q _ => ?_
  rw [if_neg]
  intro hQ
  obtain ⟨es, hes, hQe⟩ := Q.property
  rw [← hQe, List.mem_toFinset] at hQ
  have := src_private G r hr j es hes (List.mem_map_of_mem (f := Fin.val) hQ)
  apply Finset.ne_of_mem_erase hj
  exact Fin.ext (by rw [this, hri]; rfl)
theorem ld_dst {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (i : Fin N) (c : ℕ) (hc : c < L N) (hci : c / 2 = i.val) (h : dstSlot N c < nE N) :
    ld (gridNet G) σ (origPlayer G i) ⟨dstSlot N c, h⟩ = 0 := by
  unfold ld gload
  refine sum_eq_zero fun j hj => sum_eq_zero fun Q _ => ?_
  rw [if_neg]
  intro hQ
  obtain ⟨es, hes, hQe⟩ := Q.property
  rw [← hQe, List.mem_toFinset] at hQ
  have := dst_private G c hc j es hes (List.mem_map_of_mem (f := Fin.val) hQ)
  apply Finset.ne_of_mem_erase hj
  exact Fin.ext (by rw [this, hci]; rfl)
noncomputable def Λf {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (p : Fin (gridNet G).players) (n : ℕ) : ℝ :=
  if h : n < nE N then ld (gridNet G) σ p ⟨n, h⟩ else 0
theorem cost_canon {N : ℕ} (hN0 : 0 < N) (G : Coordination N)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (i : Fin N) (b : ℕ) (hb : b < 2) :
    cost (gridNet G) σ (origPlayer G i) (canonSet G (2 * i.val + b)) =
      (((srcBase N (2 * i.val + b) : ℚ) + L N - Wr G (2 * i.val + b) : ℚ) : ℝ) *
          (1 + Λf G σ (origPlayer G i) (srcSlot N (2 * i.val + b))) +
      ∑ j ∈ range (2 * i.val + b), ((hRow N (2 * i.val + b) : ℝ) / (Kc N + 1)) *
          (1 + Λf G σ (origPlayer G i) (slot N 1 (2 * i.val + b) j)) +
      ∑ r' ∈ range (L N), (wgt G (2 * i.val + b) r' : ℝ) *
          (1 + Λf G σ (origPlayer G i) (shSlot N (2 * i.val + b) r')) +
      (dstCost N (2 * i.val + b) : ℝ) *
          (1 + Λf G σ (origPlayer G i) (dstSlot N (2 * i.val + b))) := by
  have hr : 2 * i.val + b < L N := by unfold L; omega
  unfold cost
  rw [sum_canonSet hN0 G i b hb, ← canon_expand G _ hr]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  have h := canonSlots_lt N _ hr n hn
  rw [dif_pos h]
  unfold Λf; rw [dif_pos h]
  rfl
theorem T_eq (N r : ℕ) (hr : r < L N) :
    (srcBase N r : ℝ) + r * hRow N r + dstCost N r = Tc N := by
  have hle : srcBase N r + r * hRow N r ≤ Tc N := by
    unfold srcBase hRow Tc
    have h1 : r * (r + 1) ≤ L N * (L N + 1) := Nat.mul_le_mul hr.le (by omega)
    have h2 : (if r % 2 = 0 then r * Dc N else 0) ≤ L N * Dc N := by
      split_ifs
      · exact Nat.mul_le_mul_right _ hr.le
      · exact Nat.zero_le _
    have h3 : r * (Dc N * (r + 1)) = r * (r + 1) * Dc N := by ring
    have h4 : (L N * (L N + 1) + L N) * Dc N = L N * (L N + 1) * Dc N + L N * Dc N := by ring
    rw [h3, h4]
    have := Nat.mul_le_mul_right (Dc N) h1
    omega
  unfold dstCost
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
theorem horiz_small (N r : ℕ) (hN0 : 0 < N) (hr : r < L N) :
    2 * (r * hRow N r * N) < Dc N * (Kc N + 1) := by
  unfold hRow Kc
  unfold L at hr
  have hD : 0 < Dc N := by unfold Dc; positivity
  have h1 : r + 1 ≤ 2 * N := by omega
  have h2 : r * (r + 1) ≤ r * (2 * N) := Nat.mul_le_mul_left _ h1
  have h3 : (r + 1) * (2 * N) ≤ (2 * N) * (2 * N) := Nat.mul_le_mul_right _ h1
  have h4 : 2 * (r * (r + 1)) * N < 8 * N ^ 3 + 1 := by nlinarith
  have e : 2 * (r * (Dc N * (r + 1)) * N) = Dc N * (2 * (r * (r + 1)) * N) := by ring
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left h4 hD
theorem Λf_nonneg {N : ℕ} (G : Coordination N) (σ : ∀ p, PathAction (gridNet G) p → ℝ)
    (hσ : AGT.IsMixedProfile σ) (p : Fin (gridNet G).players) (n : ℕ) : 0 ≤ Λf G σ p n := by
  unfold Λf; split_ifs
  · exact ld_nonneg _ σ hσ p _
  · exact le_refl _
theorem shSlot_bounds (N r r' : ℕ) (hr : r < L N) (hr' : r' < L N) :
    ∃ ρ c, ρ < L N ∧ c < L N ∧ shSlot N r r' = slot N 0 ρ c := by
  unfold shSlot; split_ifs
  · exact ⟨r, r', hr, hr', rfl⟩
  · exact ⟨r', r, hr', hr, rfl⟩
theorem canon_upper {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hσ : AGT.IsMixedProfile σ) (i : Fin N)
    (b : ℕ) (hb : b < 2) :
    cost (gridNet G) σ (origPlayer G i) (canonSet G (2 * i.val + b)) <
      (Tc N : ℝ) + L N - (Wr G (2 * i.val + b) : ℝ) + Dc N := by
  have hr : 2 * i.val + b < L N := by unfold L; omega
  set r := 2 * i.val + b with hrdef
  have hri : r / 2 = i.val := by omega
  rw [cost_canon hN0 G σ i b hb]
  rw [← hrdef]
  have hs : Λf G σ (origPlayer G i) (srcSlot N r) = 0 := by
    have h : srcSlot N r < nE N := slot_lt N 4 r 0 (by norm_num) hr (by omega)
    unfold Λf; rw [dif_pos h]; exact ld_src G σ i r hr hri h
  have hd : Λf G σ (origPlayer G i) (dstSlot N r) = 0 := by
    have h : dstSlot N r < nE N := slot_lt N 3 (L N - 1) r (by norm_num) (by omega) hr
    unfold Λf; rw [dif_pos h]; exact ld_dst G σ i r hr hri h
  have hp : (origPlayer G i).val < N := i.isLt
  have hh : ∀ j ∈ range r, Λf G σ (origPlayer G i) (slot N 1 r j) ≤ (Kc N : ℝ) + N := by
    intro j hj
    rw [mem_range] at hj
    have h := slot_lt N 1 r j (by norm_num) hr (by omega)
    unfold Λf; rw [dif_pos h, ld_split hN0 G σ hσ _ hp,
      auxCount_h hN0 G ⟨_, h⟩ r j hr (by omega) rfl]
    linarith [origSum_le G σ hσ (origPlayer G i) ⟨_, h⟩]
  have hsh : ∀ r' ∈ range (L N), Λf G σ (origPlayer G i) (shSlot N r r') ≤ (N : ℝ) := by
    intro r' hr'
    rw [mem_range] at hr'
    obtain ⟨ρ, c, hρ, hc, he⟩ := shSlot_bounds N r r' hr hr'
    have h := slot_lt N 0 ρ c (by norm_num) hρ hc
    rw [he]
    unfold Λf; rw [dif_pos h, ld_split hN0 G σ hσ _ hp,
      auxCount_other G ⟨_, h⟩ 0 ρ c (by norm_num) hρ hc rfl]
    linarith [origSum_le G σ hσ (origPlayer G i) ⟨_, h⟩]
  have hK1 : (0 : ℝ) < Kc N + 1 := by positivity
  have hhn : (0 : ℝ) ≤ (hRow N r : ℝ) / (Kc N + 1) := by positivity
  have e1 : ∑ j ∈ range r, ((hRow N r : ℝ) / (Kc N + 1)) *
      (1 + Λf G σ (origPlayer G i) (slot N 1 r j)) ≤
      r * (((hRow N r : ℝ) / (Kc N + 1)) * (1 + (Kc N + N))) := by
    calc _ ≤ ∑ j ∈ range r, ((hRow N r : ℝ) / (Kc N + 1)) * (1 + (Kc N + N)) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (by linarith [hh j hj]) hhn
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hW : (Wr G r : ℝ) = ∑ r' ∈ range (L N), (wgt G r r' : ℝ) := by
    unfold Wr; push_cast; rfl
  have e2 : ∑ r' ∈ range (L N), (wgt G r r' : ℝ) * (1 + Λf G σ (origPlayer G i) (shSlot N r r')) ≤
      (1 + N) * (Wr G r : ℝ) := by
    rw [hW, mul_sum]
    refine sum_le_sum fun r' hr' => ?_
    have := hsh r' hr'
    have hw : (0 : ℝ) ≤ wgt G r r' := by exact_mod_cast wgt_nonneg G hG r r'
    nlinarith
  have e3 : (r : ℝ) * (((hRow N r : ℝ) / (Kc N + 1)) * (1 + (Kc N + N))) =
      r * hRow N r + r * hRow N r * N / (Kc N + 1) := by
    field_simp; ring
  have e4 : (r : ℝ) * hRow N r * N / (Kc N + 1) < Dc N / 2 := by
    rw [div_lt_iff₀ hK1]
    have := horiz_small N r hN0 hr
    have : ((2 * (r * hRow N r * N) : ℕ) : ℝ) < ((Dc N * (Kc N + 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  have e5 : (Wr G r : ℝ) ≤ 2 * N := by
    have := Wr_le G hG r; unfold L at this; exact_mod_cast this
  have e6 : (Dc N : ℝ) = 4 * N * (N + 1) := by unfold Dc; push_cast; ring
  have e7 : (1 + (N : ℝ)) * (Wr G r : ℝ) ≤ (1 + N) * (2 * N) :=
    mul_le_mul_of_nonneg_left e5 (by positivity)
  have hT := T_eq N r hr
  rw [hs, hd]
  push_cast
  nlinarith
theorem cost_ge_base {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hσ : AGT.IsMixedProfile σ) (i : Fin N)
    (S : Finset (Fin (gridNet G).edges)) :
    ∑ e ∈ S, (baseCost G e.val : ℝ) ≤ cost (gridNet G) σ (origPlayer G i) S := by
  unfold cost
  refine sum_le_sum fun e _ => ?_
  have hp : (origPlayer G i).val < N := i.isLt
  apply base_le G hG e.val _ (ld_nonneg _ σ hσ _ e)
  intro hv hk
  have hL := L_pos_of N e.val e.isLt
  have hρ := rowOf_lt N e.val hL
  have hc : colOf N e.val + 1 ≤ rowOf N e.val := by
    unfold slotValid at hv; simp only at hv; omega
  have he : e.val = slot N 1 (rowOf N e.val) (colOf N e.val) := by
    rw [← hk]; exact slot_recon N e.val
  rw [ld_split hN0 G σ hσ _ hp, auxCount_h hN0 G e _ _ hρ hc he]
  linarith [origSum_nonneg G σ hσ (origPlayer G i) e]
theorem support {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hN : NetworkNash (gridNet G) σ) (i : Fin N)
    (Q : PathAction (gridNet G) (origPlayer G i)) (h0 : Q.val ≠ canonSet G (2 * i.val))
    (h1 : Q.val ≠ canonSet G (2 * i.val + 1)) : σ (origPlayer G i) Q = 0 := by
  have hσ := hN.1
  obtain ⟨es, hes, hQ⟩ := Q.property
  rcases grid_paths N hN0 G i es hes with h | h | ⟨b, hb, hbd⟩
  · exact absurd (hQ.symm.trans h) h0
  · exact absurd (hQ.symm.trans h) h1
  · apply zero_of_worse (gridNet G) σ hN _ Q (Cact hN0 G i b hb)
    have hu := canon_upper hN0 G hG σ hσ i b hb
    have hlow := cost_ge_base hN0 G hG σ hσ i Q.val
    have hbd' : (Tc N : ℝ) + L N - (Wr G (2 * i.val + b) : ℝ) + Dc N ≤
        ∑ e ∈ es.toFinset, (baseCost G e.val : ℝ) := by exact_mod_cast hbd
    rw [hQ] at hbd'
    show cost _ σ _ (canonSet G (2 * i.val + b)) < _
    linarith
theorem Cact_ne {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (i : Fin N) :
    Cact hN0 G i 0 (by norm_num) ≠ Cact hN0 G i 1 (by norm_num) := by
  intro h
  have hv := congrArg Subtype.val h
  simp only [Cact] at hv
  have hr : 2 * i.val < L N := by unfold L; omega
  have hlt : srcSlot N (2 * i.val) < nE N := slot_lt N 4 _ 0 (by norm_num) hr (by omega)
  have hm : (⟨srcSlot N (2 * i.val), hlt⟩ : Fin (gridNet G).edges) ∈ canonSet G (2 * i.val + 0) := by
    rw [mem_canonSet]; exact src_in_canon N _
  rw [hv, mem_canonSet] at hm
  have := src_mem_canon N _ _ hr (by unfold L; omega) hm
  omega
theorem gload_orig {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hN : NetworkNash (gridNet G) σ) (j : Fin N)
    (e : Fin (gridNet G).edges) :
    gload (gridNet G) σ (origPlayer G j) e =
      (if e ∈ canonSet G (2 * j.val + 0) then σ (origPlayer G j) (Cact hN0 G j 0 (by norm_num))
        else 0) +
      (if e ∈ canonSet G (2 * j.val + 1) then σ (origPlayer G j) (Cact hN0 G j 1 (by norm_num))
        else 0) := by
  unfold gload
  rw [Finset.sum_eq_add_of_mem (Cact hN0 G j 0 (by norm_num)) (Cact hN0 G j 1 (by norm_num))
    (mem_univ _) (mem_univ _) (Cact_ne hN0 G j)]
  · rfl
  · intro c _ ⟨hc0, hc1⟩
    rw [support hN0 G hG σ hN j c (fun h => hc0 (Subtype.ext (by simpa [Cact] using h)))
      (fun h => hc1 (Subtype.ext h))]
    simp
theorem sum_C01 {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hN : NetworkNash (gridNet G) σ) (j : Fin N) :
    σ (origPlayer G j) (Cact hN0 G j 0 (by norm_num)) +
      σ (origPlayer G j) (Cact hN0 G j 1 (by norm_num)) = 1 := by
  rw [← (hN.1 (origPlayer G j)).2, Finset.sum_eq_add_of_mem (Cact hN0 G j 0 (by norm_num))
    (Cact hN0 G j 1 (by norm_num)) (mem_univ _) (mem_univ _) (Cact_ne hN0 G j)]
  intro c _ ⟨hc0, hc1⟩
  exact support hN0 G hG σ hN j c (fun h => hc0 (Subtype.ext (by simpa [Cact] using h)))
    (fun h => hc1 (Subtype.ext h))
theorem cost_exact {N : ℕ} (hN0 : 0 < N) (G : Coordination N) (hG : CoordinationValid G)
    (σ : ∀ p, PathAction (gridNet G) p → ℝ) (hN : NetworkNash (gridNet G) σ) (i : Fin N)
    (b : ℕ) (hb : b < 2) :
    cost (gridNet G) σ (origPlayer G i) (canonSet G (2 * i.val + b)) =
      (Tc N : ℝ) + L N + ∑ r' ∈ range (L N), (wgt G (2 * i.val + b) r' : ℝ) *
        piL (fun j => σ (origPlayer G j) (Cact hN0 G j 1 (by norm_num))) r' := by
  have hσ := hN.1
  have hr : 2 * i.val + b < L N := by unfold L; omega
  set r := 2 * i.val + b with hrdef
  have hri : r / 2 = i.val := by omega
  set x : Fin N → ℝ := fun j => σ (origPlayer G j) (Cact hN0 G j 1 (by norm_num)) with hxdef
  rw [cost_canon hN0 G σ i b hb]
  rw [← hrdef]
  have hp : (origPlayer G i).val < N := i.isLt
  have hs : Λf G σ (origPlayer G i) (srcSlot N r) = 0 := by
    have h : srcSlot N r < nE N := slot_lt N 4 r 0 (by norm_num) hr (by omega)
    unfold Λf; rw [dif_pos h]; exact ld_src G σ i r hr hri h
  have hd : Λf G σ (origPlayer G i) (dstSlot N r) = 0 := by
    have h : dstSlot N r < nE N := slot_lt N 3 (L N - 1) r (by norm_num) (by omega) hr
    unfold Λf; rw [dif_pos h]; exact ld_dst G σ i r hr hri h
  have hother : ∀ e : Fin (gridNet G).edges,
      (∀ j : Fin N, j ≠ i → e ∉ canonSet G (2 * j.val + 0) ∧ e ∉ canonSet G (2 * j.val + 1)) →
      origSum G σ (origPlayer G i) e = 0 := by
    intro e he
    unfold origSum
    refine sum_eq_zero fun j hj => ?_
    rw [mem_filter, mem_erase] at hj
    have hjeq : j = origPlayer G ⟨j.val, hj.2⟩ := Fin.ext rfl
    have hji : (⟨j.val, hj.2⟩ : Fin N) ≠ i := fun h => hj.1.1 (by rw [hjeq, h])
    rw [hjeq, gload_orig hN0 G hG σ hN, if_neg (he _ hji).1, if_neg (he _ hji).2]
    simp
  have hh : ∀ j ∈ range r, Λf G σ (origPlayer G i) (slot N 1 r j) = Kc N := by
    intro j hj
    rw [mem_range] at hj
    have h := slot_lt N 1 r j (by norm_num) hr (by omega)
    unfold Λf; rw [dif_pos h, ld_split hN0 G σ hσ _ hp,
      auxCount_h hN0 G ⟨_, h⟩ r j hr (by omega) rfl]
    rw [hother, zero_add]
    intro j' hj'
    have hj'L : 2 * j'.val + 1 < L N := by unfold L; omega
    constructor <;> intro hm <;> rw [mem_canonSet] at hm
    · rcases slot_mem_canon N 1 r j _ (by norm_num) hr (by omega) (by omega) hm with h | h
      · omega
      · exact hj' (Fin.ext (by omega))
    · rcases slot_mem_canon N 1 r j _ (by norm_num) hr (by omega) hj'L hm with h | h
      · omega
      · exact hj' (Fin.ext (by omega))
  have hsh : ∀ r' ∈ range (L N), (wgt G r r' : ℝ) * (1 + Λf G σ (origPlayer G i) (shSlot N r r')) =
      (wgt G r r' : ℝ) * (1 + piL x r') := by
    intro r' hr'
    rw [mem_range] at hr'
    by_cases hsame : r' / 2 = r / 2
    · rw [wgt_same N G r r' hsame.symm]; simp
    congr 2
    obtain ⟨ρ, c, hρ, hc, he, hshared, hlab⟩ : ∃ ρ c, ρ < L N ∧ c < L N ∧
        shSlot N r r' = slot N 0 ρ c ∧ isShared N ρ c ∧ ((ρ = r ∧ c = r') ∨ (ρ = r' ∧ c = r)) := by
      unfold shSlot; split_ifs with hlt
      · exact ⟨r, r', hr, hr', rfl, ⟨hlt, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have : r < r' := by omega
        exact ⟨r', r, hr', hr, rfl, ⟨this, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩
    have h := slot_lt N 0 ρ c (by norm_num) hρ hc
    rw [he]
    unfold Λf; rw [dif_pos h, ld_split hN0 G σ hσ _ hp,
      auxCount_other G ⟨_, h⟩ 0 ρ c (by norm_num) hρ hc rfl, add_zero]
    have hjN : r' / 2 < N := half_lt N r' hr'
    set jj : Fin N := ⟨r' / 2, hjN⟩
    have hjj : jj ≠ i := fun h' => hsame (by rw [hri]; exact congrArg Fin.val h')
    have hmem_iff : ∀ s, s < L N →
        ((⟨slot N 0 ρ c, h⟩ : Fin (gridNet G).edges) ∈ canonSet G s ↔ (s = r ∨ s = r')) := by
      intro s hs
      rw [mem_canonSet]
      constructor
      · intro hm
        rcases slot_mem_canon N 0 ρ c s (by norm_num) hρ hc hs hm with h' | h'
        · unfold isShared at hshared; omega
        · omega
      · intro hs'
        apply sh_in_canon N ρ c s hρ hshared
        omega
    unfold origSum
    rw [Finset.sum_eq_single_of_mem (origPlayer G jj)]
    · rw [gload_orig hN0 G hG σ hN jj]
      have hL0 : 2 * jj.val + 0 < L N := by unfold L; omega
      have hL1 : 2 * jj.val + 1 < L N := by unfold L; omega
      have m0 := hmem_iff _ hL0
      have m1 := hmem_iff _ hL1
      have hjv : jj.val = r' / 2 := rfl
      unfold piL
      rw [dif_pos hjN]
      have h01 := sum_C01 hN0 G hG σ hN jj
      by_cases hpar : r' % 2 = 1
      · rw [if_neg (fun hm => by have := m0.1 hm; omega), if_pos (m1.2 (by omega)), if_pos hpar]
        simp [hxdef, jj]
      · rw [if_pos (m0.2 (by omega)), if_neg (fun hm => by have := m1.1 hm; omega), if_neg hpar]
        simp only [hxdef, add_zero]
        linarith
    · rw [mem_filter, mem_erase]
      exact ⟨⟨fun h' => hjj (by
        have := congrArg Fin.val h'; exact Fin.ext this), mem_univ _⟩, hjN⟩
    · intro j hj hjne
      rw [mem_filter, mem_erase] at hj
      have hjeq : j = origPlayer G ⟨j.val, hj.2⟩ := Fin.ext rfl
      have hji : (⟨j.val, hj.2⟩ : Fin N) ≠ i := fun h' => hj.1.1 (by rw [hjeq, h'])
      have hjj' : j.val ≠ r' / 2 := fun h' => hjne (Fin.ext h')
      rw [hjeq, gload_orig hN0 G hG σ hN]
      have hL0 : 2 * j.val + 0 < L N := by unfold L; have := hj.2; omega
      have hL1 : 2 * j.val + 1 < L N := by unfold L; have := hj.2; omega
      have hii : i.val ≠ j.val := fun h' => hji (Fin.ext h'.symm)
      rw [if_neg (by rw [hmem_iff _ hL0]; omega), if_neg (by rw [hmem_iff _ hL1]; omega)]
      simp
  have hK1 : (0 : ℝ) < Kc N + 1 := by positivity
  rw [sum_congr rfl (fun j hj => by rw [hh j hj]), sum_congr rfl hsh, hs, hd]
  have hW : (Wr G r : ℝ) = ∑ r' ∈ range (L N), (wgt G r r' : ℝ) := by
    unfold Wr; push_cast; rfl
  have e1 : ∑ r' ∈ range (L N), (wgt G r r' : ℝ) * (1 + piL x r') =
      (Wr G r : ℝ) + ∑ r' ∈ range (L N), (wgt G r r' : ℝ) * piL x r' := by
    rw [hW, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, sum_const, card_range, nsmul_eq_mul]
  have hT := T_eq N r hr
  have e2 : (r : ℝ) * ((hRow N r : ℝ) / (Kc N + 1) * (1 + Kc N)) = r * hRow N r := by
    field_simp; ring
  push_cast
  linarith
theorem util_linear {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i : Fin N) :
    coordinationUtility G x i =
      (1 - x i) * coordinationUtility G (Function.update x i 0) i +
        x i * coordinationUtility G (Function.update x i 1) i := by
  unfold coordinationUtility
  have h1 : ∀ j ∈ univ.filter (fun j => i < j ∧ G.edge i j = true),
      edgeExpectation G x i j = (1 - x i) * edgeExpectation G (Function.update x i 0) i j +
        x i * edgeExpectation G (Function.update x i 1) i j := by
    intro j hj
    rw [mem_filter] at hj
    have hne : j ≠ i := ne_of_gt hj.2.1
    unfold edgeExpectation
    simp only [Function.update_self, Function.update_of_ne hne]; ring
  have h2 : ∀ j ∈ univ.filter (fun j => j < i ∧ G.edge j i = true),
      edgeExpectation G x j i = (1 - x i) * edgeExpectation G (Function.update x i 0) j i +
        x i * edgeExpectation G (Function.update x i 1) j i := by
    intro j hj
    rw [mem_filter] at hj
    have hne : j ≠ i := ne_of_lt hj.2.1
    unfold edgeExpectation
    simp only [Function.update_self, Function.update_of_ne hne]; ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum]
  ring
end NetworkEquilibriumCLS.LinearNash.Grid.ND
open NetworkEquilibriumCLS.LinearNash.Grid NetworkEquilibriumCLS.LinearNash.Grid.ND in
theorem solution : ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N), CoordinationValid G →
    ∀ a : SparseAnswer (Grid.gridNet G), SparseAnswerValid (Grid.gridNet G) a →
      CoordinationNash G (fun i => (Grid.decodeX G a i : ℝ)) := by
  intro N hN0 G hG a ha
  set σ := sparseProfile (gridNet G) a with hσdef
  have hN : NetworkNash (gridNet G) σ := ha.2
  have hσ := hN.1
  set x : Fin N → ℝ := fun j => σ (origPlayer G j) (Cact hN0 G j 1 (by norm_num)) with hxdef
  have hx : (fun i => (decodeX G a i : ℝ)) = x := by
    funext i
    rw [hxdef]
    simp only [hσdef]
    rw [sparse_eq]
    rfl
  rw [hx]
  refine ⟨fun i => ⟨(hσ _).1 _, ?_⟩, fun i β => ?_⟩
  · have := sum_C01 hN0 G hG σ hN i
    have := (hσ (origPlayer G i)).1 (Cact hN0 G i 0 (by norm_num))
    simp only [hxdef]; linarith
  · have h01 := sum_C01 hN0 G hG σ hN i
    have hsum : ∑ P, σ (origPlayer G i) P * cost (gridNet G) σ (origPlayer G i) P.val =
        (1 - x i) * cost (gridNet G) σ (origPlayer G i) (canonSet G (2 * i.val + 0)) +
          x i * cost (gridNet G) σ (origPlayer G i) (canonSet G (2 * i.val + 1)) := by
      rw [Finset.sum_eq_add_of_mem (Cact hN0 G i 0 (by norm_num)) (Cact hN0 G i 1 (by norm_num))
        (mem_univ _) (mem_univ _) (Cact_ne hN0 G i)]
      · simp only [hxdef]
        rw [show σ (origPlayer G i) (Cact hN0 G i 0 (by norm_num)) =
          1 - σ (origPlayer G i) (Cact hN0 G i 1 (by norm_num)) by linarith]
        rfl
      · intro c _ ⟨hc0, hc1⟩
        rw [support hN0 G hG σ hN i c (fun h => hc0 (Subtype.ext (by simpa [Cact] using h)))
          (fun h => hc1 (Subtype.ext h))]
        simp
    have n0 := nash_ineq (gridNet G) σ hN (origPlayer G i) (Cact hN0 G i 0 (by norm_num))
    have n1 := nash_ineq (gridNet G) σ hN (origPlayer G i) (Cact hN0 G i 1 (by norm_num))
    rw [hsum] at n0 n1
    have c0 := cost_exact hN0 G hG σ hN i 0 (by norm_num)
    have c1 := cost_exact hN0 G hG σ hN i 1 (by norm_num)
    have k0 := coord_identity G x i false
    have k1 := coord_identity G x i true
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, if_false, if_true] at k0 k1
    have hl := util_linear G x i
    change _ ≤ cost _ σ _ (canonSet G (2 * i.val + 0)) at n0
    change _ ≤ cost _ σ _ (canonSet G (2 * i.val + 1)) at n1
    rw [c0, c1] at n0 n1
    rw [← hxdef] at c0 c1 n0 n1
    have hx0 := (hσ (origPlayer G i)).1 (Cact hN0 G i 1 (by norm_num))
    cases β
    · simp only [Bool.false_eq_true, if_false]
      nlinarith
    · simp only [if_true]
      nlinarith
