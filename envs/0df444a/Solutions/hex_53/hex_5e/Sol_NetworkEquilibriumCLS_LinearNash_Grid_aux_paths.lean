-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Grid.aux_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:51.698664+00:00
-- url     : https://prove2.me/submissions/ec3ff2d4-c066-4274-ac31-1ad36ee44e4f

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G1

theorem dm (a b c : ℕ) (h : b < c) : (a * c + b) / c = a ∧ (a * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem lt_sq {L ρ j : ℕ} (hρ : ρ < L) (hj : j < L) : ρ * L + j < L * L := by nlinarith

theorem slot_lt (N k ρ j : ℕ) (hk : k < 5) (hρ : ρ < L N) (hj : j < L N) : slot N k ρ j < nE N := by
  unfold slot nE
  have := lt_sq hρ hj
  nlinarith

theorem slot_dec (N k ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) :
    kindOf N (slot N k ρ j) = k ∧ rowOf N (slot N k ρ j) = ρ ∧ colOf N (slot N k ρ j) = j := by
  have h1 := lt_sq hρ hj
  have e1 : slot N k ρ j = k * (L N * L N) + (ρ * L N + j) := by unfold slot; ring
  have e2 : slot N k ρ j = (k * L N + ρ) * L N + j := by unfold slot; ring
  obtain ⟨a1, a2⟩ := dm k (ρ * L N + j) (L N * L N) h1
  obtain ⟨b1, b2⟩ := dm ρ j (L N) hj
  obtain ⟨c1, c2⟩ := dm (k * L N + ρ) j (L N) hj
  refine ⟨?_, ?_, ?_⟩
  · unfold kindOf; rw [e1, a1]
  · unfold rowOf; rw [e1, a2, b1]
  · unfold colOf; rw [e2, c2]

theorem slot_decomp (N e : ℕ) (he : e < nE N) :
    e = slot N (kindOf N e) (rowOf N e) (colOf N e) ∧ kindOf N e < 5 := by
  have hL := L_pos_of N e he
  have hLL : 0 < L N * L N := Nat.mul_pos hL hL
  constructor
  · unfold slot kindOf rowOf colOf
    have h1 := Nat.div_add_mod e (L N * L N)
    have h2 := Nat.div_add_mod (e % (L N * L N)) (L N)
    have h3 : e % (L N * L N) % L N = e % L N := Nat.mod_mod_of_dvd e (Dvd.intro_left _ rfl)
    rw [← h3]
    nlinarith
  · unfold kindOf nE at *
    exact Nat.div_lt_of_lt_mul (by linarith)

def posR (N v : ℕ) : ℕ := v / 2 / L N
def posC (N v : ℕ) : ℕ := v / 2 % L N

theorem node_pos (N ρ j k : ℕ) (hj : j < L N) (hk : k < 2) :
    posR N (node N ρ j k) = ρ ∧ posC N (node N ρ j k) = j ∧ node N ρ j k % 2 = k := by
  have h : node N ρ j k / 2 = ρ * L N + j := by unfold node; omega
  obtain ⟨b1, b2⟩ := dm ρ j (L N) hj
  refine ⟨?_, ?_, ?_⟩
  · unfold posR; rw [h, b1]
  · unfold posC; rw [h, b2]
  · unfold node; omega

theorem node_inj (N ρ j k ρ' j' k' : ℕ) (hj : j < L N) (hk : k < 2) (hj' : j' < L N) (hk' : k' < 2)
    (h : node N ρ j k = node N ρ' j' k') : ρ = ρ' ∧ j = j' ∧ k = k' := by
  have a := node_pos N ρ j k hj hk
  have b := node_pos N ρ' j' k' hj' hk'
  rw [h] at a
  exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.symm.trans b.2.2⟩

theorem hIn_eq (N ρ j : ℕ) : hIn N ρ j = node N ρ j 0 := rfl
theorem hOut_eq (N ρ j : ℕ) : ∃ k < 2, hOut N ρ j = node N ρ j k ∧ (isShared N ρ j → k = 1) := by
  unfold hOut; split_ifs with h
  · exact ⟨0, by norm_num, rfl, fun h2 => absurd h.2 (h2.2)⟩
  · exact ⟨1, by norm_num, rfl, fun _ => rfl⟩
theorem vIn_eq (N ρ j : ℕ) : ∃ k < 2, vIn N ρ j = node N ρ j k ∧ (isShared N ρ j → k = 0) := by
  unfold vIn; split_ifs with h
  · exact ⟨1, by norm_num, rfl, fun h2 => absurd h.2 (h2.2)⟩
  · exact ⟨0, by norm_num, rfl, fun _ => rfl⟩
theorem vOut_eq (N ρ j : ℕ) : ∃ k < 2, vOut N ρ j = node N ρ j k ∧ (j < ρ → k = 1) := by
  unfold vOut; split_ifs with h
  · exact ⟨0, by norm_num, rfl, fun h2 => by omega⟩
  · exact ⟨1, by norm_num, rfl, fun _ => rfl⟩

theorem edge_cases (N e : ℕ) (he : e < nE N) :
    (∃ ρ j, isShared N ρ j ∧ ρ < L N ∧ e = slot N 0 ρ j ∧ tailN N e = node N ρ j 0 ∧
        headN N e = node N ρ j 1) ∨
    (∃ ρ j, j + 1 ≤ ρ ∧ ρ < L N ∧ e = slot N 1 ρ j ∧ tailN N e = hOut N ρ j ∧
        headN N e = hIn N ρ (j + 1)) ∨
    (∃ ρ j, j ≤ ρ ∧ ρ + 1 < L N ∧ e = slot N 2 ρ j ∧ tailN N e = vOut N ρ j ∧
        headN N e = vIn N (ρ + 1) j) ∨
    (∃ ρ j, ρ + 1 = L N ∧ j < L N ∧ e = slot N 3 ρ j ∧ tailN N e = vOut N ρ j ∧
        headN N e = tV N (j / 2)) ∨
    (∃ ρ, ρ < L N ∧ e = slot N 4 ρ 0 ∧ tailN N e = sV N (ρ / 2) ∧ headN N e = hIn N ρ 0) ∨
    (tailN N e = dummy N e 0 ∧ headN N e = dummy N e 1) := by
  have hL := L_pos_of N e he
  have hr := rowOf_lt N e hL
  have hc := colOf_lt N e hL
  obtain ⟨hdec, hk⟩ := slot_decomp N e he
  by_cases hv : slotValid N e
  · have hv' := hv
    unfold slotValid at hv'
    simp only at hv'
    have ht : tailN N e = (if kindOf N e = 0 then node N (rowOf N e) (colOf N e) 0
        else if kindOf N e = 1 then hOut N (rowOf N e) (colOf N e)
        else if kindOf N e = 2 then vOut N (rowOf N e) (colOf N e)
        else if kindOf N e = 3 then vOut N (rowOf N e) (colOf N e)
        else sV N (rowOf N e / 2)) := by unfold tailN; simp only; rw [if_pos hv]
    have hh : headN N e = (if kindOf N e = 0 then node N (rowOf N e) (colOf N e) 1
        else if kindOf N e = 1 then hIn N (rowOf N e) (colOf N e + 1)
        else if kindOf N e = 2 then vIn N (rowOf N e + 1) (colOf N e)
        else if kindOf N e = 3 then tV N (colOf N e / 2)
        else hIn N (rowOf N e) 0) := by unfold headN; simp only; rw [if_pos hv]
    rcases hv' with ⟨h0, hs⟩ | ⟨h0, hs⟩ | ⟨h0, hs, hs2⟩ | ⟨h0, hs⟩ | ⟨h0, hs⟩
    · left
      refine ⟨_, _, hs, hr, ?_, ?_, ?_⟩
      · rw [← h0]; exact hdec
      · rw [ht, if_pos h0]
      · rw [hh, if_pos h0]
    · right; left
      refine ⟨_, _, hs, hr, ?_, ?_, ?_⟩
      · rw [← h0]; exact hdec
      · rw [ht, if_neg (by omega), if_pos h0]
      · rw [hh, if_neg (by omega), if_pos h0]
    · right; right; left
      refine ⟨_, _, hs, hs2, ?_, ?_, ?_⟩
      · rw [← h0]; exact hdec
      · rw [ht, if_neg (by omega), if_neg (by omega), if_pos h0]
      · rw [hh, if_neg (by omega), if_neg (by omega), if_pos h0]
    · right; right; right; left
      refine ⟨_, _, hs, hc, ?_, ?_, ?_⟩
      · rw [← h0]; exact hdec
      · rw [ht, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h0]
      · rw [hh, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h0]
    · right; right; right; right; left
      refine ⟨_, hr, ?_, ?_, ?_⟩
      · rw [← h0, ← hs]; exact hdec
      · rw [ht, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [hh, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · right; right; right; right; right
    constructor
    · unfold tailN; simp only; rw [if_neg hv]
    · unfold headN; simp only; rw [if_neg hv]

def ordV (N v : ℕ) : ℕ :=
  if v < 2 * (L N * L N) then
    (if v % 2 = 0 ∧ isBridge N (posR N v) (posC N v) then 2 * (posR N v + posC N v) + 2
     else 2 * (posR N v + posC N v) + 1 + v % 2)
  else if v < 2 * (L N * L N) + N then 0
  else if v < 2 * (L N * L N) + 2 * N then 4 * L N + 2
  else (v - 2 * (L N * L N) - 2 * N) % 2

def rowPot (N v : ℕ) : ℕ :=
  if v < 2 * (L N * L N) then posR N v
  else if v < 2 * (L N * L N) + N then 0
  else if v < 2 * (L N * L N) + 2 * N then L N
  else 0

theorem ordV_node (N ρ j k : ℕ) (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    ordV N (node N ρ j k) = if k = 0 ∧ isBridge N ρ j then 2 * (ρ + j) + 2 else 2 * (ρ + j) + 1 + k := by
  have hlt := node_lt N ρ j k hρ hj hk
  obtain ⟨a, b, c⟩ := node_pos N ρ j k hj hk
  unfold ordV; rw [if_pos hlt, a, b, c]

theorem ordV_node_bounds (N ρ j k : ℕ) (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    2 * (ρ + j) + 1 ≤ ordV N (node N ρ j k) ∧ ordV N (node N ρ j k) ≤ 2 * (ρ + j) + 2 := by
  rw [ordV_node N ρ j k hρ hj hk]; split_ifs <;> omega

theorem rowPot_node (N ρ j k : ℕ) (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    rowPot N (node N ρ j k) = ρ := by
  have hlt := node_lt N ρ j k hρ hj hk
  unfold rowPot; rw [if_pos hlt, (node_pos N ρ j k hj hk).1]

theorem sV_vals (N i : ℕ) (hi : i < N) : ordV N (sV N i) = 0 ∧ rowPot N (sV N i) = 0 := by
  unfold ordV rowPot sV
  constructor
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]

theorem tV_vals (N i : ℕ) (hi : i < N) : ordV N (tV N i) = 4 * L N + 2 ∧ rowPot N (tV N i) = L N := by
  unfold ordV rowPot tV
  constructor
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem dummy_vals (N e k : ℕ) (hk : k < 2) : ordV N (dummy N e k) = k ∧ rowPot N (dummy N e k) = 0 := by
  unfold ordV rowPot dummy
  constructor
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem ordV_edge (N e : ℕ) (he : e < nE N) : ordV N (tailN N e) < ordV N (headN N e) := by
  have hL := L_pos_of N e he
  rcases edge_cases N e he with ⟨ρ, j, hs, hρ, -, ht, hh⟩ | ⟨ρ, j, hs, hρ, -, ht, hh⟩ |
      ⟨ρ, j, hs, hρ, -, ht, hh⟩ | ⟨ρ, j, hs, hj, -, ht, hh⟩ | ⟨ρ, hρ, -, ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh, ordV_node N ρ j 0 hρ (by unfold isShared at hs; omega) (by norm_num),
      ordV_node N ρ j 1 hρ (by unfold isShared at hs; omega) (by norm_num)]
    have : ¬ isBridge N ρ j := by unfold isShared at hs; unfold isBridge; omega
    simp [this]
  · obtain ⟨k, hk, hk2, -⟩ := hOut_eq N ρ j
    rw [ht, hh, hk2, hIn_eq]
    have a := ordV_node_bounds N ρ j k hρ (by omega) hk
    have b := ordV_node_bounds N ρ (j + 1) 0 hρ (by omega) (by norm_num)
    omega
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    obtain ⟨k', hk', hk2', -⟩ := vIn_eq N (ρ + 1) j
    rw [ht, hh, hk2, hk2']
    have a := ordV_node_bounds N ρ j k (by omega) (by omega) hk
    have b := ordV_node_bounds N (ρ + 1) j k' hρ (by omega) hk'
    omega
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    rw [ht, hh, hk2, (tV_vals N _ (half_lt N j hj)).1]
    have a := ordV_node_bounds N ρ j k (by omega) hj hk
    omega
  · rw [ht, hh, (sV_vals N _ (half_lt N ρ hρ)).1, hIn_eq]
    have b := ordV_node_bounds N ρ 0 0 hρ hL (by norm_num)
    omega
  · rw [ht, hh, (dummy_vals N e 0 (by norm_num)).1, (dummy_vals N e 1 (by norm_num)).1]; norm_num

theorem rowPot_edge (N e : ℕ) (he : e < nE N) : rowPot N (tailN N e) ≤ rowPot N (headN N e) := by
  have hL := L_pos_of N e he
  rcases edge_cases N e he with ⟨ρ, j, hs, hρ, -, ht, hh⟩ | ⟨ρ, j, hs, hρ, -, ht, hh⟩ |
      ⟨ρ, j, hs, hρ, -, ht, hh⟩ | ⟨ρ, j, hs, hj, -, ht, hh⟩ | ⟨ρ, hρ, -, ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh, rowPot_node N ρ j 0 hρ (by unfold isShared at hs; omega) (by norm_num),
      rowPot_node N ρ j 1 hρ (by unfold isShared at hs; omega) (by norm_num)]
  · obtain ⟨k, hk, hk2, -⟩ := hOut_eq N ρ j
    rw [ht, hh, hk2, hIn_eq, rowPot_node N ρ j k hρ (by omega) hk,
      rowPot_node N ρ (j + 1) 0 hρ (by omega) (by norm_num)]
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    obtain ⟨k', hk', hk2', -⟩ := vIn_eq N (ρ + 1) j
    rw [ht, hh, hk2, hk2', rowPot_node N ρ j k (by omega) (by omega) hk,
      rowPot_node N (ρ + 1) j k' hρ (by omega) hk']
    omega
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    rw [ht, hh, hk2, (tV_vals N _ (half_lt N j hj)).2, rowPot_node N ρ j k (by omega) hj hk]
    omega
  · rw [ht, hh, (sV_vals N _ (half_lt N ρ hρ)).2]; omega
  · rw [ht, hh, (dummy_vals N e 0 (by norm_num)).2, (dummy_vals N e 1 (by norm_num)).2]

def recov (N t h : ℕ) : ℕ :=
  if 2 * (L N * L N) + 2 * N ≤ t then (t - 2 * (L N * L N) - 2 * N) / 2
  else if 2 * (L N * L N) ≤ t then slot N 4 (posR N h) 0
  else if 2 * (L N * L N) ≤ h then slot N 3 (L N - 1) (posC N t)
  else if posR N h = posR N t ∧ posC N h = posC N t then slot N 0 (posR N t) (posC N t)
  else if posR N h = posR N t then slot N 1 (posR N t) (posC N t)
  else slot N 2 (posR N t) (posC N t)

theorem recov_edge (N e : ℕ) (he : e < nE N) : recov N (tailN N e) (headN N e) = e := by
  have hL := L_pos_of N e he
  rcases edge_cases N e he with ⟨ρ, j, hs, hρ, he', ht, hh⟩ | ⟨ρ, j, hs, hρ, he', ht, hh⟩ |
      ⟨ρ, j, hs, hρ, he', ht, hh⟩ | ⟨ρ, j, hs, hj, he', ht, hh⟩ | ⟨ρ, hρ, he', ht, hh⟩ | ⟨ht, hh⟩
  · have hj : j < L N := by unfold isShared at hs; omega
    have a1 := node_lt N ρ j 0 hρ hj (by norm_num)
    have a2 := node_lt N ρ j 1 hρ hj (by norm_num)
    have p1 := node_pos N ρ j 0 hj (by norm_num)
    have p2 := node_pos N ρ j 1 hj (by norm_num)
    rw [ht, hh, he']; unfold recov
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by rw [p1.1, p2.1], by rw [p1.2.1, p2.2.1]⟩,
      p1.1, p1.2.1]
  · obtain ⟨k, hk, hk2, -⟩ := hOut_eq N ρ j
    have a1 := node_lt N ρ j k hρ (by omega) hk
    have a2 := node_lt N ρ (j + 1) 0 hρ (by omega) (by norm_num)
    have p1 := node_pos N ρ j k (by omega) hk
    have p2 := node_pos N ρ (j + 1) 0 (by omega) (by norm_num)
    rw [ht, hh, he', hk2, hIn_eq]; unfold recov
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by rw [p1.2.1, p2.2.1]; omega),
      if_pos (by rw [p1.1, p2.1]), p1.1, p1.2.1]
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    obtain ⟨k', hk', hk2', -⟩ := vIn_eq N (ρ + 1) j
    have a1 := node_lt N ρ j k (by omega) (by omega) hk
    have a2 := node_lt N (ρ + 1) j k' hρ (by omega) hk'
    have p1 := node_pos N ρ j k (by omega) hk
    have p2 := node_pos N (ρ + 1) j k' (by omega) hk'
    rw [ht, hh, he', hk2, hk2']; unfold recov
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by rw [p1.1, p2.1]; omega),
      if_neg (by rw [p1.1, p2.1]; omega), p1.1, p1.2.1]
  · obtain ⟨k, hk, hk2, -⟩ := vOut_eq N ρ j
    have a1 := node_lt N ρ j k (by omega) hj hk
    have p1 := node_pos N ρ j k hj hk
    have hj2 := half_lt N j hj
    rw [ht, hh, he', hk2]; unfold recov
    rw [if_neg (by omega), if_neg (by omega), if_pos (by unfold tV; omega), p1.2.1]
    congr 1; omega
  · have p2 := node_pos N ρ 0 0 hL (by norm_num)
    have hj2 := half_lt N ρ hρ
    rw [ht, hh, he', hIn_eq]; unfold recov
    rw [if_neg (by unfold sV; omega), if_pos (by unfold sV; omega), p2.1]
  · rw [ht, hh]; unfold recov dummy
    rw [if_pos (by omega)]; omega

def Walk (G : Network) : Fin G.vertices → List (Fin G.edges) → Fin G.vertices → Prop
  | s, [], t => s = t
  | s, e :: es, t => G.tail e = s ∧ Walk G (G.head e) es t

theorem walk_last (G : Network) : ∀ (es : List (Fin G.edges)) (s t : Fin G.vertices),
    Walk G s es t → (s :: es.map G.head).getLast? = some t
  | [], s, t, h => by simp [Walk] at h; simp [h]
  | e :: es, s, t, h => by
    have := walk_last G es (G.head e) t h.2
    simp only [List.map_cons, List.getLast?_cons_cons]
    exact this

theorem walk_idx (G : Network) : ∀ (es : List (Fin G.edges)) (s t : Fin G.vertices),
    Walk G s es t → ∀ j (hj : j < es.length),
      (s :: es.map G.head)[j]? = some (G.tail es[j]) ∧ (s :: es.map G.head)[j + 1]? = some (G.head es[j])
  | [], s, t, h, j, hj => by simp at hj
  | e :: es, s, t, h, j, hj => by
    rcases j with _ | j
    · simp [h.1]
    · have := walk_idx G es (G.head e) t h.2 j (by simpa using hj)
      simpa using this

theorem walk_nodup (G : Network) (ord : Fin G.vertices → ℕ) (hord : ∀ e, ord (G.tail e) < ord (G.head e)) :
    ∀ (es : List (Fin G.edges)) (s t : Fin G.vertices), Walk G s es t →
      (∀ v ∈ es.map G.head, ord s < ord v) ∧ (s :: es.map G.head).Nodup
  | [], s, t, h => by simp
  | e :: es, s, t, h => by
    obtain ⟨ih1, ih2⟩ := walk_nodup G ord hord es (G.head e) t h.2
    have hs : ord s < ord (G.head e) := h.1 ▸ hord e
    have hall : ∀ v ∈ (e :: es).map G.head, ord s < ord v := by
      intro v hv
      simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hs
      · exact hs.trans (ih1 v hv)
    refine ⟨hall, ?_⟩
    rw [List.nodup_cons]
    refine ⟨fun hm => lt_irrefl _ (hall s hm), ?_⟩
    simpa using ih2

theorem walk_isPath (G : Network) (p : Fin G.players) (es : List (Fin G.edges))
    (ord : Fin G.vertices → ℕ) (hord : ∀ e, ord (G.tail e) < ord (G.head e))
    (hw : Walk G (G.source p) es (G.sink p)) : IsPath G p es := by
  refine ⟨G.source p :: es.map G.head, (walk_nodup G ord hord es _ _ hw).2, by simp, by simp,
    walk_last G es _ _ hw, fun j => walk_idx G es _ _ hw j.val j.isLt⟩

def WalkN (N : ℕ) : ℕ → List ℕ → ℕ → Prop
  | s, [], t => s = t
  | s, e :: es, t => tailN N e = s ∧ WalkN N (headN N e) es t

theorem walkN_append (N : ℕ) : ∀ (l1 l2 : List ℕ) (s m t : ℕ),
    WalkN N s l1 m → WalkN N m l2 t → WalkN N s (l1 ++ l2) t
  | [], l2, s, m, t, h1, h2 => by simp only [WalkN] at h1; subst h1; simpa using h2
  | e :: l1, l2, s, m, t, h1, h2 => ⟨h1.1, walkN_append N l1 l2 _ m t h1.2 h2⟩

theorem walk_of_walkN {N : ℕ} (G : Coordination N) : ∀ (l : List ℕ) (s t : Fin (gridNet G).vertices),
    (∀ e ∈ l, e < nE N) → WalkN N s.val l t.val →
      Walk (gridNet G) s (l.filterMap fun e => if h : e < nE N then some ⟨e, h⟩ else none) t
  | [], s, t, _, h => by simp only [WalkN] at h; simp [Walk, Fin.ext h]
  | e :: l, s, t, hl, h => by
    have he : e < nE N := hl e (by simp)
    rw [List.filterMap_cons, dif_pos he]
    refine ⟨Fin.ext h.1, ?_⟩
    exact walk_of_walkN G l _ t (fun x hx => hl x (by simp [hx])) h.2

theorem slot_th (N k ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) (hv : slotValid N (slot N k ρ j)) :
    tailN N (slot N k ρ j) = (if k = 0 then node N ρ j 0 else if k = 1 then hOut N ρ j
        else if k = 2 then vOut N ρ j else if k = 3 then vOut N ρ j else sV N (ρ / 2)) ∧
    headN N (slot N k ρ j) = (if k = 0 then node N ρ j 1 else if k = 1 then hIn N ρ (j + 1)
        else if k = 2 then vIn N (ρ + 1) j else if k = 3 then tV N (j / 2) else hIn N ρ 0) := by
  obtain ⟨a, b, c⟩ := slot_dec N k ρ j hρ hj
  constructor
  · unfold tailN; simp only; rw [if_pos hv, a, b, c]
  · unfold headN; simp only; rw [if_pos hv, a, b, c]

theorem slotValid_iff (N k ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) :
    slotValid N (slot N k ρ j) ↔ ((k = 0 ∧ isShared N ρ j) ∨ (k = 1 ∧ j + 1 ≤ ρ) ∨
      (k = 2 ∧ j ≤ ρ ∧ ρ + 1 < L N) ∨ (k = 3 ∧ ρ + 1 = L N) ∨ (k = 4 ∧ j = 0)) := by
  obtain ⟨a, b, c⟩ := slot_dec N k ρ j hρ hj
  unfold slotValid; simp only; rw [a, b, c]

theorem walkN_single (N e s t : ℕ) (h1 : tailN N e = s) (h2 : headN N e = t) : WalkN N s [e] t :=
  ⟨h1, h2⟩

theorem rowStep (N r j : ℕ) (hr : r < L N) (hj : j < r) :
    WalkN N (hIn N r j) ((if isShared N r j then [slot N 0 r j] else []) ++ [slot N 1 r j]) (hIn N r (j + 1)) := by
  have hj' : j < L N := by omega
  have v1 : slotValid N (slot N 1 r j) := (slotValid_iff N 1 r j hr hj').2 (Or.inr (Or.inl ⟨rfl, by omega⟩))
  obtain ⟨t1, h1⟩ := slot_th N 1 r j hr hj' v1
  simp only [show (1:ℕ) ≠ 0 from by norm_num, if_false, if_true] at t1 h1
  split_ifs with hs
  · have v0 : slotValid N (slot N 0 r j) := (slotValid_iff N 0 r j hr hj').2 (Or.inl ⟨rfl, hs⟩)
    obtain ⟨t0, h0⟩ := slot_th N 0 r j hr hj' v0
    simp only [if_true] at t0 h0
    obtain ⟨k, hk, hk2, hk3⟩ := hOut_eq N r j
    refine ⟨t0, h0.symm ▸ ?_⟩
    refine ⟨?_, h1⟩
    rw [t1, hk2, hk3 hs]
  · have hb : isBridge N r j := by unfold isShared at hs; unfold isBridge; omega
    refine ⟨?_, h1⟩
    rw [t1]; unfold hOut; rw [if_pos hb]; rfl

theorem rowWalk (N r : ℕ) (hr : r < L N) : ∀ m, m ≤ r →
    WalkN N (hIn N r 0) ((List.range m).flatMap fun j =>
      (if isShared N r j then [slot N 0 r j] else []) ++ [slot N 1 r j]) (hIn N r m)
  | 0, _ => by simp [WalkN]
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact walkN_append N _ _ _ _ _ (rowWalk N r hr m (by omega)) (rowStep N r m hr (by omega))

def cur (N r t : ℕ) : ℕ := if t = 0 then hIn N r r else vIn N (r + t) r

theorem colPre (N r t : ℕ) (hrt : r + t < L N) :
    WalkN N (cur N r t) (if isShared N (r + t) r then [slot N 0 (r + t) r] else []) (vOut N (r + t) r) := by
  have hr : r < L N := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : ¬ isShared N (r + 0) r := by unfold isShared; omega
    rw [if_neg this]
    show cur N r 0 = vOut N (r + 0) r
    unfold cur vOut hIn; simp
  · split_ifs with hs
    · have v0 : slotValid N (slot N 0 (r + t) r) := (slotValid_iff N 0 (r + t) r hrt hr).2 (Or.inl ⟨rfl, hs⟩)
      obtain ⟨t0, h0⟩ := slot_th N 0 (r + t) r hrt hr v0
      simp only [if_true] at t0 h0
      refine ⟨?_, ?_⟩
      · rw [t0]; unfold cur vIn; rw [if_neg (by omega), if_neg (by unfold isShared at hs; unfold isBridge; omega)]
      · show headN N (slot N 0 (r + t) r) = vOut N (r + t) r
        rw [h0]; unfold vOut; rw [if_neg (by omega)]
    · have hb : isBridge N (r + t) r := by unfold isShared at hs; unfold isBridge; omega
      show cur N r t = vOut N (r + t) r
      unfold cur vIn vOut; rw [if_neg (by omega), if_pos hb, if_neg (by omega)]

def colF (N r t : ℕ) : List ℕ :=
  (if isShared N (r + t) r then [slot N 0 (r + t) r] else []) ++
    [if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r]

theorem colStep (N r t : ℕ) (hrt : r + t + 1 < L N) : WalkN N (cur N r t) (colF N r t) (cur N r (t + 1)) := by
  have hr : r < L N := by omega
  unfold colF; rw [if_pos hrt]
  refine walkN_append N _ _ _ _ _ (colPre N r t (by omega)) ?_
  have v2 : slotValid N (slot N 2 (r + t) r) :=
    (slotValid_iff N 2 (r + t) r (by omega) hr).2 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hrt⟩)))
  obtain ⟨t2, h2⟩ := slot_th N 2 (r + t) r (by omega) hr v2
  simp only [show (2:ℕ) ≠ 0 from by norm_num, show (2:ℕ) ≠ 1 from by norm_num, if_false, if_true] at t2 h2
  refine walkN_single N _ _ _ t2 ?_
  rw [h2]; unfold cur; rw [if_neg (by omega), Nat.add_assoc]

theorem colLast (N r t : ℕ) (hrt : r + t + 1 = L N) : WalkN N (cur N r t) (colF N r t) (tV N (r / 2)) := by
  have hr : r < L N := by omega
  unfold colF; rw [if_neg (show ¬ (r + t + 1 < L N) by omega)]
  refine walkN_append N _ _ _ _ _ (colPre N r t (by omega)) ?_
  have v3 : slotValid N (slot N 3 (r + t) r) :=
    (slotValid_iff N 3 (r + t) r (by omega) hr).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hrt⟩))))
  obtain ⟨t3, h3⟩ := slot_th N 3 (r + t) r (by omega) hr v3
  simp only [show (3:ℕ) ≠ 0 from by norm_num, show (3:ℕ) ≠ 1 from by norm_num,
    show (3:ℕ) ≠ 2 from by norm_num, if_false, if_true] at t3 h3
  exact walkN_single N _ _ _ t3 h3

theorem colWalk (N r : ℕ) (hr : r < L N) : ∀ m, r + m < L N →
    WalkN N (cur N r 0) ((List.range m).flatMap (colF N r)) (cur N r m)
  | 0, _ => by simp [WalkN]
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact walkN_append N _ _ _ _ _ (colWalk N r hr m (by omega)) (colStep N r m (by omega))

theorem canon_walkN (N r : ℕ) (hr : r < L N) : WalkN N (sV N (r / 2)) (canonSlots N r) (tV N (r / 2)) := by
  have hL : 0 < L N := by omega
  unfold canonSlots
  have v4 : slotValid N (slot N 4 r 0) := (slotValid_iff N 4 r 0 hr hL).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨t4, h4⟩ := slot_th N 4 r 0 hr hL v4
  simp only [show (4:ℕ) ≠ 0 from by norm_num, show (4:ℕ) ≠ 1 from by norm_num,
    show (4:ℕ) ≠ 2 from by norm_num, show (4:ℕ) ≠ 3 from by norm_num, if_false] at t4 h4
  refine walkN_append N _ _ _ (hIn N r r) _ (walkN_append N _ _ _ (hIn N r 0) _ (walkN_single N _ _ _ t4 h4)
    (rowWalk N r hr r le_rfl)) ?_
  have hcol : (List.range (L N - r)).flatMap (fun t =>
      (if isShared N (r + t) r then [slot N 0 (r + t) r] else []) ++
      [if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r]) =
      (List.range (L N - r - 1)).flatMap (colF N r) ++ colF N r (L N - r - 1) := by
    have : L N - r = (L N - r - 1) + 1 := by omega
    rw [this, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
  rw [hcol]
  have h0 : cur N r 0 = hIn N r r := by unfold cur; simp
  rw [← h0]
  exact walkN_append N _ _ _ _ _ (colWalk N r hr _ (by omega)) (colLast N r _ (by omega))

theorem canon_lt (N r : ℕ) (hr : r < L N) : ∀ e ∈ canonSlots N r, e < nE N := by
  have hL : 0 < L N := by omega
  intro e he
  simp only [canonSlots, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at he
  rcases he with (rfl | ⟨j, hj, he⟩) | ⟨t, ht, he⟩
  · exact slot_lt N 4 r 0 (by norm_num) hr hL
  · split_ifs at he <;> simp only [List.mem_singleton, List.not_mem_nil, false_or] at he <;>
      (try rcases he with rfl | rfl) <;> (try subst he) <;> exact slot_lt _ _ _ _ (by norm_num) hr (by omega)
  · split_ifs at he <;> simp only [List.mem_singleton, List.not_mem_nil, false_or] at he <;>
      (try rcases he with rfl | rfl) <;> (try subst he) <;> exact slot_lt _ _ _ _ (by norm_num) (by omega) hr

theorem nodup_idx {α : Type} {l : List α} (h : l.Nodup) {a b : ℕ} {x : α} (ha : l[a]? = some x)
    (hb : l[b]? = some x) : a = b := by
  rw [List.getElem?_eq_some_iff] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  exact (List.Nodup.getElem_inj_iff h).1 (ha2.trans hb2.symm)

theorem path_mono (G : Network) (f : Fin G.vertices → ℕ) (hf : ∀ e, f (G.tail e) ≤ f (G.head e))
    (es : List (Fin G.edges)) (vs : List (Fin G.vertices)) (hlen : vs.length = es.length + 1)
    (hidx : ∀ j : Fin es.length, vs[j.val]? = some (G.tail es[j.val]) ∧ vs[j.val + 1]? = some (G.head es[j.val])) :
    ∀ m, m + 1 < vs.length → ∀ x y, vs[1]? = some x → vs[m + 1]? = some y → f x ≤ f y
  | 0, _, x, y, hx, hy => by rw [hx] at hy; cases hy; exact le_rfl
  | m + 1, hm, x, y, hx, hy => by
    have hm' : m + 1 < es.length := by omega
    obtain ⟨h1, h2⟩ := hidx ⟨m + 1, hm'⟩
    have ih := path_mono G f hf es vs hlen hidx m (by omega) x _ hx h1
    rw [h2] at hy; cases hy
    exact ih.trans (hf _)

end NetworkEquilibriumCLS.LinearNash.Grid.G1

open NetworkEquilibriumCLS.LinearNash.Grid NetworkEquilibriumCLS.LinearNash.Grid.G1

theorem canon_isPath_main :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (i : Fin N) (b : ℕ), b < 2 →
      IsPath (Grid.gridNet G) (Grid.origPlayer G i) (Grid.canonPath G (2 * i.val + b)) := by
  intro N hN G i b hb
  have hr : 2 * i.val + b < L N := by unfold L; omega
  apply walk_isPath _ _ _ (fun v => ordV N v.val) (fun e => ordV_edge N e.val e.isLt)
  unfold canonPath
  apply walk_of_walkN G _ _ _ (canon_lt N _ hr)
  have hs : ((gridNet G).source (origPlayer G i)).val = sV N ((2 * i.val + b) / 2) := by
    show srcN N i.val = _
    unfold srcN; rw [if_pos i.isLt]; congr 1; omega
  have ht : ((gridNet G).sink (origPlayer G i)).val = tV N ((2 * i.val + b) / 2) := by
    show dstN N i.val = _
    unfold dstN; rw [if_pos i.isLt]; congr 1; omega
  rw [hs, ht]
  exact canon_walkN N _ hr

theorem aux_paths_main :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (p : Fin (Grid.gridNet G).players), N ≤ p.val →
      ∀ es : List (Fin (Grid.gridNet G).edges), IsPath (Grid.gridNet G) p es →
        es.map Fin.val =
          (if (p.val - N) / Grid.Kc N % Grid.L N + 1 ≤ (p.val - N) / Grid.Kc N / Grid.L N then
            [Grid.slot N 1 ((p.val - N) / Grid.Kc N / Grid.L N) ((p.val - N) / Grid.Kc N % Grid.L N)]
          else []) := by
  intro N hN G p hp es hpath
  have hpl : p.val < nP N := p.isLt
  obtain ⟨hρL, hjL⟩ := aux_slot_lt N (p.val - N) (by unfold nP at hpl; omega)
  have hL : 0 < L N := by omega
  set ρ := (p.val - N) / Kc N / L N with hρdef
  set j := (p.val - N) / Kc N % L N with hjdef
  have hsrc : ((gridNet G).source p).val = if j + 1 ≤ ρ then hOut N ρ j else node N ρ j 0 := by
    show srcN N p.val = _
    unfold srcN auxSrc; rw [if_neg (by omega)]
  have hdst : ((gridNet G).sink p).val = if j + 1 ≤ ρ then hIn N ρ (j + 1) else node N ρ j 0 := by
    show dstN N p.val = _
    unfold dstN auxDst; rw [if_neg (by omega)]
  obtain ⟨vs, hnd, hlen, hhead, hlast, hidx⟩ := hpath
  rw [List.getLast?_eq_getElem?] at hlast
  have h0 : vs[0]? = some ((gridNet G).source p) := by
    rw [← List.head?_eq_getElem?]; exact hhead
  split_ifs with hc
  · rw [if_pos hc] at hsrc hdst
    rcases es with _ | ⟨e, rest⟩
    · exfalso
      simp only [List.length_nil, zero_add] at hlen
      rw [hlen] at hlast
      rw [h0] at hlast
      have hsd := congrArg Fin.val (Option.some_injective _ hlast)
      rw [hsrc, hdst] at hsd
      have hsrc := hsd
      obtain ⟨k, hk, hk2, -⟩ := hOut_eq N ρ j
      rw [hk2, hIn_eq] at hsrc
      have := node_inj N ρ j k ρ (j + 1) 0 hjL hk (by omega) (by norm_num) hsrc
      omega
    · obtain ⟨i0, i1⟩ := hidx ⟨0, by simp⟩
      simp only [List.getElem_cons_zero] at i0 i1
      rw [h0] at i0
      have htail : tailN N e.val = hOut N ρ j := by
        have := congrArg Fin.val (Option.some_injective _ i0)
        rw [hsrc] at this; exact this.symm
      have hlast' := hlast
      rw [hlen] at hlast'
      simp only [List.length_cons, Nat.add_sub_cancel] at hlast'
      have hmono := path_mono (gridNet G) (fun v => rowPot N v.val) (fun e => rowPot_edge N e.val e.isLt)
        _ vs hlen hidx (rest.length) (by simp [hlen]) _ _ i1 hlast'
      rw [hdst, hIn_eq, rowPot_node N ρ (j + 1) 0 hρL (by omega) (by norm_num)] at hmono
      obtain ⟨k, hk, hk2, hk3⟩ := hOut_eq N ρ j
      rw [hk2] at htail
      have hgrid : node N ρ j k < 2 * (L N * L N) := node_lt N ρ j k hρL hjL hk
      rcases edge_cases N e.val e.isLt with ⟨ρ', j', hs, hρ', he', ht, hh⟩ | ⟨ρ', j', hs, hρ', he', ht, hh⟩ |
          ⟨ρ', j', hs, hρ', he', ht, hh⟩ | ⟨ρ', j', hs, hj', he', ht, hh⟩ | ⟨ρ', hρ', he', ht, hh⟩ | ⟨ht, hh⟩
      · exfalso
        rw [ht] at htail
        have := node_inj N ρ' j' 0 ρ j k (by unfold isShared at hs; omega) (by norm_num) hjL hk htail
        obtain ⟨rfl, rfl, hk0⟩ := this
        have := hk3 hs; omega
      · obtain ⟨k', hk', hk2', -⟩ := hOut_eq N ρ' j'
        rw [ht, hk2'] at htail
        obtain ⟨rfl, rfl, -⟩ := node_inj N ρ' j' k' ρ j k (by omega) hk' hjL hk htail
        have hhd : (gridNet G).head e = (gridNet G).sink p := by
          apply Fin.ext; rw [hdst]; exact hh
        rw [hhd] at i1
        have := nodup_idx hnd i1 hlast'
        have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr0
        simp [he']
      · exfalso
        obtain ⟨k', hk', hk2', -⟩ := vOut_eq N ρ' j'
        rw [ht, hk2'] at htail
        obtain ⟨rfl, rfl, -⟩ := node_inj N ρ' j' k' ρ j k (by omega) hk' hjL hk htail
        obtain ⟨k'', hk'', hk2'', -⟩ := vIn_eq N (ρ + 1) j
        have : rowPot N ((gridNet G).head e).val = ρ + 1 := by
          show rowPot N (headN N e.val) = _
          rw [hh, hk2'', rowPot_node N _ _ _ hρ' hjL hk'']
        omega
      · exfalso
        obtain ⟨k', hk', hk2', -⟩ := vOut_eq N ρ' j'
        rw [ht, hk2'] at htail
        obtain ⟨rfl, rfl, -⟩ := node_inj N ρ' j' k' ρ j k hj' hk' hjL hk htail
        have : rowPot N ((gridNet G).head e).val = L N := by
          show rowPot N (headN N e.val) = _
          rw [hh, (tV_vals N _ (half_lt N _ hj')).2]
        omega
      · exfalso; rw [ht] at htail; unfold sV at htail; omega
      · exfalso; rw [ht] at htail; unfold dummy at htail; omega
  · rw [if_neg hc] at hsrc hdst
    rcases es with _ | ⟨e, rest⟩
    · rfl
    · exfalso
      have hsd : (gridNet G).source p = (gridNet G).sink p := Fin.ext (hsrc.trans hdst.symm)
      rw [hsd] at h0
      have := nodup_idx hnd h0 hlast
      simp [hlen] at this

namespace NetworkEquilibriumCLS.LinearNash.Grid.G1

theorem wUp_bounds {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r r' : ℕ) :
    0 ≤ wUp G r r' ∧ wUp G r r' ≤ 1 := by
  unfold wUp
  split_ifs with h h2
  · have := hG ⟨r / 2, by omega⟩ ⟨r' / 2, h.2⟩ (Fin.mk_lt_mk.2 h.1) h2 (decide (r % 2 = 1)) (decide (r' % 2 = 1))
    constructor <;> linarith [this.1, this.2]
  · norm_num
  · norm_num

theorem wgt_bounds {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r r' : ℕ) :
    0 ≤ wgt G r r' ∧ wgt G r r' ≤ 1 := by
  unfold wgt
  have a := wUp_bounds G hG r r'
  have b := wUp_bounds G hG r' r
  by_cases h : r / 2 < r' / 2
  · have : wUp G r' r = 0 := by unfold wUp; rw [dif_neg (by omega)]
    rw [this]; constructor <;> linarith
  · have : wUp G r r' = 0 := by unfold wUp; rw [dif_neg (by omega)]
    rw [this]; constructor <;> linarith

theorem Wr_le {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (r : ℕ) : Wr G r ≤ L N := by
  unfold Wr
  calc ∑ r' ∈ Finset.range (L N), wgt G r r' ≤ ∑ r' ∈ Finset.range (L N), (1 : ℚ) :=
        Finset.sum_le_sum (fun r' _ => (wgt_bounds G hG r r').2)
    _ = L N := by simp

theorem alphaQ_nonneg {N : ℕ} (G : Coordination N) (hG : CoordinationValid G) (e : ℕ) : 0 ≤ alphaQ G e := by
  unfold alphaQ; simp only
  split_ifs
  · exact (wgt_bounds G hG _ _).1
  · positivity
  · exact le_rfl
  · positivity
  · have := Wr_le G hG (rowOf N e)
    have : (0 : ℚ) ≤ srcBase N (rowOf N e) := by positivity
    linarith
  · exact le_rfl

end NetworkEquilibriumCLS.LinearNash.Grid.G1

theorem grid_valid_main :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N), CoordinationValid G →
      NetworkValid (Grid.gridNet G) ∧ NetworkDAG (Grid.gridNet G) ∧ NetworkSimple (Grid.gridNet G) := by
  intro N hN G hG
  have hL : 0 < L N := by unfold L; omega
  refine ⟨⟨?_, ?_, fun e => alphaQ_nonneg G hG e.val, ?_⟩, ⟨fun v => ordV N v.val, fun e => ordV_edge N e.val e.isLt⟩, ?_⟩
  · show 0 < nP N; unfold nP; omega
  · show 0 < nV N; unfold nV; omega
  · intro p
    by_cases hp : p.val < N
    · refine ⟨canonPath G (2 * p.val), ?_⟩
      have := canon_isPath_main N hN G ⟨p.val, hp⟩ 0 (by norm_num)
      have hpe : origPlayer G ⟨p.val, hp⟩ = p := Fin.ext rfl
      simpa [hpe] using this
    · have hpl : p.val < nP N := p.isLt
      obtain ⟨hρL, hjL⟩ := aux_slot_lt N (p.val - N) (by unfold nP at hpl; omega)
      set ρ := (p.val - N) / Kc N / L N with hρdef
      set j := (p.val - N) / Kc N % L N with hjdef
      have hsrc : ((gridNet G).source p).val = if j + 1 ≤ ρ then hOut N ρ j else node N ρ j 0 := by
        show srcN N p.val = _
        unfold srcN auxSrc; rw [if_neg hp]
      have hdst : ((gridNet G).sink p).val = if j + 1 ≤ ρ then hIn N ρ (j + 1) else node N ρ j 0 := by
        show dstN N p.val = _
        unfold dstN auxDst; rw [if_neg hp]
      by_cases hc : j + 1 ≤ ρ
      · rw [if_pos hc] at hsrc hdst
        refine ⟨_, walk_isPath _ _ _ (fun v => ordV N v.val) (fun e => ordV_edge N e.val e.isLt)
          (walk_of_walkN G [slot N 1 ρ j] _ _ ?_ ?_)⟩
        · intro e he; simp at he; subst he; exact slot_lt N 1 ρ j (by norm_num) hρL hjL
        · have v1 : slotValid N (slot N 1 ρ j) := (slotValid_iff N 1 ρ j hρL hjL).2 (Or.inr (Or.inl ⟨rfl, hc⟩))
          obtain ⟨t1, h1⟩ := slot_th N 1 ρ j hρL hjL v1
          simp only [show (1:ℕ) ≠ 0 from by norm_num, if_false, if_true] at t1 h1
          rw [hsrc, hdst]
          exact walkN_single N _ _ _ t1 h1
      · rw [if_neg hc] at hsrc hdst
        refine ⟨[], walk_isPath _ _ _ (fun v => ordV N v.val) (fun e => ordV_edge N e.val e.isLt) ?_⟩
        exact Fin.ext (hsrc.trans hdst.symm)
  · intro e f ht hh
    apply Fin.ext
    have a := recov_edge N e.val e.isLt
    have b := recov_edge N f.val f.isLt
    have ht' : tailN N e.val = tailN N f.val := congrArg Fin.val ht
    have hh' : headN N e.val = headN N f.val := congrArg Fin.val hh
    rw [← a, ← b, ht', hh']


theorem solution :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (p : Fin (Grid.gridNet G).players), N ≤ p.val →
      ∀ es : List (Fin (Grid.gridNet G).edges), IsPath (Grid.gridNet G) p es →
        es.map Fin.val =
          (if (p.val - N) / Grid.Kc N % Grid.L N + 1 ≤ (p.val - N) / Grid.Kc N / Grid.L N then
            [Grid.slot N 1 ((p.val - N) / Grid.Kc N / Grid.L N) ((p.val - N) / Grid.Kc N % Grid.L N)]
          else []) :=
  aux_paths_main
