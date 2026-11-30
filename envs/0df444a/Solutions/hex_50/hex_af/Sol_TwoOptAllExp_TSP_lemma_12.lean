-- Prove2me | solution 1 for TwoOptAllExp.TSP.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:29:16.866664+00:00
-- url     : https://prove2.me/submissions/b2da4afe-53c3-4743-be5f-4b96434b44fe

import Mathlib
import Theorems.hex_95.hex_fd.Thm_TwoOptAllExp_TSP_tour_structure
import Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
import Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
import Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

open Pt

/-- weight of a named pair in `G'_n`. -/
def wtF_Wp (n : ℕ) (p : Sym2 Pt) : ℕ := (edgeWeight? n p).getD (2 * maxWeight n + 1)

/-- weight of a list of named pairs. -/
def wtF_sum (n : ℕ) (l : List (Sym2 Pt)) : ℕ := (l.map (wtF_Wp n)).sum

/-- the two pairs at `C_n`. -/
def wtF_Cn (n : ℕ) (s : Var → ℕ) : List (Sym2 Pt) := [s(C n, endX s n), s(C n, endY s n)]

/-- contribution of the interior layer `F_i`. -/
def wtF_lay (n : ℕ) (s : Var → ℕ) (i : ℕ) : ℕ :=
  wtF_sum n (pairsUpper s i) + wtF_sum n (pairsLower s i)

theorem wtF_Wp_mk {n : ℕ} (hn : 1 ≤ n) (u v : Pt) :
    wtF_Wp n s(u, v) = (wtP n u v).getD (2 * maxWeight n + 1) := by
  simp [wtF_Wp, edgeWeight?_eq n hn]

theorem wtF_len_upper (s : Var → ℕ) (i : ℕ) : (pairsUpper s i).length = 2 := by
  unfold pairsUpper; split <;> rfl

theorem wtF_len_lower (s : Var → ℕ) (i : ℕ) : (pairsLower s i).length = 3 := by
  unfold pairsLower; split <;> rfl

theorem wtF_len_F0 (s : Var → ℕ) : (pairsF0 s).length = 2 := by
  unfold pairsF0; split <;> rfl

theorem wtF_flatMap_len {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih, Nat.mul_succ]; ring

theorem wtF_flatMap_sum {α : Type} (l : List α) (f : α → List (Sym2 Pt)) (g : Sym2 Pt → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem wtF_range'_sum (h : ℕ → ℕ) (m a : ℕ) :
    ((List.range' a m).map h).sum = ∑ k ∈ Finset.range m, h (a + k) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro k _; congr 1; ring

/-- the list whose `toFinset` is `stateEdges`. -/
def wtF_L (n : ℕ) (s : Var → ℕ) : List (Sym2 Pt) :=
  fixedEdges n ++ pairsF0 s ++
    (List.range' 1 (n - 1)).flatMap (fun i => pairsUpper s i ++ pairsLower s i) ++
    [s(C n, endX s n), s(C n, endY s n)]

theorem wtF_L_len (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) : (wtF_L n s).length = 13 * n - 3 := by
  have h1 : ((List.range n).flatMap (fun i =>
    [s(A i, A'' i), s(A'' i, A' i), s(B i, B'' i), s(B'' i, B' i),
     s(C i, C'' i), s(C'' i, C' i)])).length = 6 * n := by
    rw [wtF_flatMap_len _ _ 6 (fun _ => rfl)]; simp
  have h2 : ((List.range' 1 (n - 1)).flatMap (fun i => [s(D i, D'' i), s(D'' i, D' i)])).length
      = 2 * (n - 1) := by
    rw [wtF_flatMap_len _ _ 2 (fun _ => rfl)]; simp
  have h3 : ((List.range' 1 (n - 1)).flatMap (fun i => pairsUpper s i ++ pairsLower s i)).length
      = 5 * (n - 1) := by
    rw [wtF_flatMap_len _ _ 5 (fun i => by simp [wtF_len_upper, wtF_len_lower])]; simp
  simp only [wtF_L, fixedEdges, List.length_append, h1, h2, h3, wtF_len_F0, List.length_cons,
    List.length_nil]
  omega

theorem wtF_L_nodup (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : (wtF_L n s).Nodup := by
  have hc : (wtF_L n s).toFinset.card = 13 * n - 3 := by
    have e1 : (wtF_L n s).toFinset = stateEdges n s := rfl
    rw [e1, ← raw_tourOf n hn s, card_raw, (tourOf_isTour n hn s hs hv).card_eq, card_Vtx n hn]
  rw [List.card_toFinset, ← wtF_L_len n hn s] at hc
  have := (List.dedup_sublist (wtF_L n s)).eq_of_length hc
  rw [← this]; exact List.nodup_dedup _

theorem wtF_weight (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) :
    edgeSetWeight (weight n) (tourOf n s) = wtF_sum n (fixedEdges n) + wtF_sum n (pairsF0 s) +
      (∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) + wtF_sum n (wtF_Cn n s) := by
  unfold edgeSetWeight
  have hw : ∀ e : Sym2 (Vtx n), weight n e = wtF_Wp n (e.map Subtype.val) := fun _ => rfl
  simp_rw [hw]
  rw [← Finset.sum_image (f := wtF_Wp n) (g := Sym2.map Subtype.val)
    (fun x _ y _ h => Sym2.map.injective Subtype.val_injective h)]
  change ∑ p ∈ raw (tourOf n s), wtF_Wp n p = _
  rw [raw_tourOf n hn s]
  change ∑ p ∈ (wtF_L n s).toFinset, wtF_Wp n p = _
  rw [List.sum_toFinset _ (wtF_L_nodup n hn s hs hv)]
  simp only [wtF_L, List.map_append, List.sum_append]
  rw [wtF_flatMap_sum]
  simp only [List.map_append, List.sum_append]
  rw [wtF_range'_sum (fun i => ((pairsUpper s i).map (wtF_Wp n)).sum +
      ((pairsLower s i).map (wtF_Wp n)).sum)]
  simp [wtF_sum, wtF_lay, wtF_Cn]


/-! ### Table 6 -/

/-- upper gadget contribution, `(x, y) = (A_{i-1}, A_i)`, `d = D_i`. -/
def wtF_tU (b x y d : ℕ) : ℕ :=
  if x = 0 then
    if y = 0 then (if d = 0 then 1 else if d = 1 then 2 * b - 2 else 2 * b - 3)
    else (if d = 0 then 2 * b - 3 else 1)
  else
    if y = 0 then (if d = 0 then b - 1 else if d = 1 then 3 * b - 4 else b)
    else (if d = 0 then b else b - 1)

/-- lower gadget contribution, `(x, y) = (B_{i-1}, B_i)`, `e = E_i`. -/
def wtF_tL (c x y e : ℕ) : ℕ :=
  if x = 0 then
    if y = 0 then (if e = 0 then 0 else if e = 1 then 5 else 4)
    else (if e = 0 then c - 1 else if e = 1 then c + 4 else if e = 2 then 1
      else if e = 3 then c + 1 else c)
  else
    if y = 0 then (if e = 0 then 2 else 1)
    else (if e = 0 then c + 1 else if e = 1 then c else if e = 2 then 2
      else if e = 3 then 1 else 0)

/-- contribution of `F_0`, `(x, y, z) = (A_0, B_0, C_0)`. -/
def wtF_tF0 (a x y z : ℕ) : ℕ :=
  if x = 0 then
    if y = 0 then (if z = 0 then 0 else a + 3) else (if z = 0 then a - 1 else a)
  else
    if y = 0 then (if z = 0 then 4 else 3) else (if z = 0 then a + 3 else 0)

theorem wtF_bW_ge (n i : ℕ) (hn : 1 ≤ n) : 11 ≤ bW n i := by
  unfold bW aConst
  have h1 : 8 ≤ 2 ^ (n + 2) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  nlinarith

theorem wtF_U (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n)
    (hx : s (.A (i - 1)) ≤ 1) (hy : s (.A i) ≤ 1) (hd : s (.D i) ≤ 2)
    (hval : s (.D i) = 2 → s (.A i) = 0) :
    wtF_sum n (pairsUpper s i) = wtF_tU (bW n i) (s (.A (i - 1))) (s (.A i)) (s (.D i)) := by
  have hb := wtF_bW_ge n i hn
  have e1 : i - 1 + 1 = i := Nat.sub_add_cancel h1
  have hi0 : i ≠ 0 := by omega
  have hne : i - 1 ≠ i := by omega
  have hne' : i ≠ i - 1 := by omega
  have hlt : i - 1 < n := by omega
  rcases (by omega : s (.A (i - 1)) = 0 ∨ s (.A (i - 1)) = 1) with hx | hx <;>
  rcases (by omega : s (.A i) = 0 ∨ s (.A i) = 1) with hy | hy <;>
  rcases (by omega : s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2) with hd | hd | hd <;>
  simp_all [wtF_sum, pairsUpper, endX, endA, wtF_Wp_mk hn, wtF_tU, wtP, wtO]
  all_goals omega

theorem wtF_cW_ge (n i : ℕ) (h2 : i < n) : 4 ≤ cW n i := by
  unfold cW
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n + 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem wtF_Lw (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n)
    (hx : s (.B (i - 1)) ≤ 1) (hy : s (.B i) ≤ 1) (he : s (.E i) ≤ 4)
    (h34 : s (.E i) = 3 ∨ s (.E i) = 4 → s (.B i) = 1)
    (h2v : s (.E i) = 2 → ¬ (s (.B (i - 1)) = 1 ∧ s (.B i) = 0)) :
    wtF_sum n (pairsLower s i) = wtF_tL (cW n i) (s (.B (i - 1))) (s (.B i)) (s (.E i)) := by
  have hc := wtF_cW_ge n i h2
  have e1 : i - 1 + 1 = i := Nat.sub_add_cancel h1
  have hi0 : i ≠ 0 := by omega
  have hne : i - 1 ≠ i := by omega
  have hne' : i ≠ i - 1 := by omega
  have hlt : i - 1 < n := by omega
  have hin : i ≠ n := by omega
  have hq1 : i + 1 ≠ i - 1 := by omega
  have hq2 : i - 1 + 1 ≠ i - 1 := by omega
  rcases (by omega : s (.B (i - 1)) = 0 ∨ s (.B (i - 1)) = 1) with hx | hx <;>
  rcases (by omega : s (.B i) = 0 ∨ s (.B i) = 1) with hy | hy <;>
  rcases (by omega : s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4)
    with he | he | he | he | he <;>
  simp_all [wtF_sum, pairsLower, endY, endB, wtF_Wp_mk hn, wtF_tL, wtP, wtO]
  all_goals omega
  all_goals omega

theorem wtF_aConst_ge (n : ℕ) (hn : 1 ≤ n) : 11 ≤ aConst n := by
  unfold aConst
  have h1 : 8 ≤ 2 ^ (n + 2) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem wtF_F0 (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ)
    (hx : s (.A 0) ≤ 1) (hy : s (.B 0) ≤ 1) (hz : s .C0 ≤ 1) :
    wtF_sum n (pairsF0 s) = wtF_tF0 (aConst n) (s (.A 0)) (s (.B 0)) (s .C0) := by
  have ha := wtF_aConst_ge n hn
  have hn0 : n ≠ 0 := by omega
  have hn0' : 0 ≠ n := by omega
  rcases (by omega : s (.A 0) = 0 ∨ s (.A 0) = 1) with hx | hx <;>
  rcases (by omega : s (.B 0) = 0 ∨ s (.B 0) = 1) with hy | hy <;>
  rcases (by omega : s .C0 = 0 ∨ s .C0 = 1) with hz | hz <;>
  simp_all [wtF_sum, pairsF0, endA, endB, wtF_Wp_mk hn, wtF_tF0, wtP, wtO]
  all_goals omega

theorem wtF_Fn (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) :
    wtF_sum n (wtF_Cn n s) = if s (.A (n - 1)) = 0 then aConst n * 2 ^ n else 0 := by
  have hn0 : n ≠ 0 := by omega
  have e1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hne : n - 1 ≠ n := by omega
  have hne' : n ≠ n - 1 := by omega
  rcases (by omega : s (.A (n - 1)) = 0 ∨ s (.A (n - 1)) ≠ 0) with hx | hx <;>
  rcases (by omega : s (.B (n - 1)) = 0 ∨ s (.B (n - 1)) ≠ 0) with hy | hy <;>
  simp_all [wtF_sum, wtF_Cn, endX, endY, wtF_Wp_mk hn, wtP, wtO]
  

/-! ### Valid-assignment versions -/

theorem wtF_Uv (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hsA : IsAssignment n s) (hsV : ValidStates n s)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
    wtF_sum n (pairsUpper s i) = wtF_tU (bW n i) (s (.A (i - 1))) (s (.A i)) (s (.D i)) := by
  have a1 := (hsA (.A (i - 1))).1 (by simp [Var.Exists]; omega)
  have a2 := (hsA (.A i)).1 (by simp [Var.Exists]; omega)
  have a3 := (hsA (.D i)).1 (by simp [Var.Exists]; omega)
  simp only [Var.numValues] at a1 a2 a3
  exact wtF_U n hn s i h1 h2 (by omega) (by omega) (by omega) (hsV i h1 h2).2.1

theorem wtF_Lv (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hsA : IsAssignment n s) (hsV : ValidStates n s)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
    wtF_sum n (pairsLower s i) = wtF_tL (cW n i) (s (.B (i - 1))) (s (.B i)) (s (.E i)) := by
  have a1 := (hsA (.B (i - 1))).1 (by simp [Var.Exists]; omega)
  have a2 := (hsA (.B i)).1 (by simp [Var.Exists]; omega)
  have a3 := (hsA (.E i)).1 (by simp [Var.Exists]; omega)
  simp only [Var.numValues] at a1 a2 a3
  obtain ⟨-, -, v3, v4⟩ := hsV i h1 h2
  refine wtF_Lw n hn s i h1 h2 (by omega) (by omega) (by omega) v4 ?_
  intro he hc; exact v3 he (by rw [hc.1, hc.2])

theorem wtF_F0v (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hsA : IsAssignment n s) :
    wtF_sum n (pairsF0 s) = wtF_tF0 (aConst n) (s (.A 0)) (s (.B 0)) (s .C0) := by
  have a1 := (hsA (.A 0)).1 (by simp [Var.Exists]; omega)
  have a2 := (hsA (.B 0)).1 (by simp [Var.Exists]; omega)
  have a3 := (hsA .C0).1 (by simp [Var.Exists])
  simp only [Var.numValues] at a1 a2 a3
  exact wtF_F0 n hn s (by omega) (by omega) (by omega)

theorem wtF_up_congr (s t : Var → ℕ) (i : ℕ) (h1 : s (.A (i - 1)) = t (.A (i - 1)))
    (h2 : s (.A i) = t (.A i)) (h3 : s (.D i) = t (.D i)) : pairsUpper s i = pairsUpper t i := by
  simp [pairsUpper, endX, endA, h1, h2, h3]

theorem wtF_lo_congr (s t : Var → ℕ) (i : ℕ) (h1 : s (.B (i - 1)) = t (.B (i - 1)))
    (h2 : s (.B i) = t (.B i)) (h3 : s (.E i) = t (.E i)) : pairsLower s i = pairsLower t i := by
  simp [pairsLower, endY, endB, h1, h2, h3]

theorem wtF_F0_congr (s t : Var → ℕ) (h1 : s (.A 0) = t (.A 0)) (h2 : s (.B 0) = t (.B 0))
    (h3 : s .C0 = t .C0) : pairsF0 s = pairsF0 t := by
  simp [pairsF0, endA, endB, h1, h2, h3]

theorem wtF_Cn_congr (n : ℕ) (s t : Var → ℕ) (h1 : s (.A (n - 1)) = t (.A (n - 1)))
    (h2 : s (.B (n - 1)) = t (.B (n - 1))) : wtF_Cn n s = wtF_Cn n t := by
  simp [wtF_Cn, endX, endY, h1, h2]

theorem wtF_sum0 (m : ℕ) (f g : ℕ → ℕ) (h : ∀ k < m, f k = g k) :
    (∑ k ∈ Finset.range m, (f k : ℤ)) - ∑ k ∈ Finset.range m, (g k : ℤ) = 0 := by
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k (Finset.mem_range.1 hk)])]; ring

theorem wtF_sum1 (m : ℕ) (f g : ℕ → ℕ) (p : ℕ) (hp : p < m) (h : ∀ k < m, k ≠ p → f k = g k) :
    (∑ k ∈ Finset.range m, (f k : ℤ)) - ∑ k ∈ Finset.range m, (g k : ℤ) = (f p : ℤ) - g p := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single p (fun k hk hkp => by rw [h k (Finset.mem_range.1 hk) hkp]; ring)
    (fun h' => absurd (Finset.mem_range.2 hp) h')]

theorem wtF_sum2 (m : ℕ) (f g : ℕ → ℕ) (p q : ℕ) (hp : p < m) (hq : q < m) (hpq : p ≠ q)
    (h : ∀ k < m, k ≠ p → k ≠ q → f k = g k) :
    (∑ k ∈ Finset.range m, (f k : ℤ)) - ∑ k ∈ Finset.range m, (g k : ℤ) =
      ((f p : ℤ) - g p) + ((f q : ℤ) - g q) := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add p q hpq (fun k hk hkp => by
      rw [h k (Finset.mem_range.1 hk) hkp.1 hkp.2]; ring)
    (fun h' => absurd (Finset.mem_range.2 hp) h') (fun h' => absurd (Finset.mem_range.2 hq) h')]

/-! ### Arithmetic kernels -/

theorem wtF_kC0 (a x y z z' : ℕ) (ha : 11 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hz' : z' ≤ 1) (hne : z ≠ z') :
    ((z = 0 ∧ z' = 1 ∧ x = 1) ∨ (z = 1 ∧ z' = 0 ∧ x = 0)) ↔
      0 < (wtF_tF0 a x y z : ℤ) - wtF_tF0 a x y z' := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
  rcases (by omega : z' = 0 ∨ z' = 1) with rfl | rfl <;>
  simp [wtF_tF0] <;> omega

theorem wtF_kD (b x y d d' : ℕ) (hb : 11 ≤ b) (hx : x ≤ 1) (hy : y ≤ 1) (hd : d ≤ 2)
    (hd' : d' ≤ 2) (hne : d ≠ d') (v1 : d = 2 → y = 0) (v2 : d' = 2 → y = 0) :
    ((Precedes [1, 2, 0] d d' ∧ y = 0) ∨ (d = 0 ∧ d' = 1 ∧ y = 1)) ↔
      0 < (wtF_tU b x y d : ℤ) - wtF_tU b x y d' := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;>
  rcases (by omega : d' = 0 ∨ d' = 1 ∨ d' = 2) with rfl | rfl | rfl <;>
  simp +decide [wtF_tU, Precedes] <;> omega


theorem wtF_kE (c x y e e' : ℕ) (hc : 4 ≤ c) (hx : x ≤ 1) (hy : y ≤ 1) (he : e ≤ 4)
    (he' : e' ≤ 4) (hne : e ≠ e') (v1 : e = 3 ∨ e = 4 → y = 1) (v2 : e = 2 → ¬ (x = 1 ∧ y = 0))
    (v1' : e' = 3 ∨ e' = 4 → y = 1) (v2' : e' = 2 → ¬ (x = 1 ∧ y = 0)) :
    ((Precedes [1, 2, 0] e e' ∧ (x, y) = (0, 0)) ∨ (Precedes [1, 3, 4, 0, 2] e e' ∧ (x, y) = (0, 1)) ∨
      (e = 0 ∧ e' = 1 ∧ (x, y) = (1, 0)) ∨ (Precedes [0, 1, 2, 3, 4] e e' ∧ (x, y) = (1, 1))) ↔
      0 < (wtF_tL c x y e : ℤ) - wtF_tL c x y e' := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4) with rfl | rfl | rfl | rfl | rfl <;>
  simp +decide [wtF_tL, Precedes] at * <;> omega

theorem wtF_kA1 (a x x' y z : ℕ) (ha : 11 ≤ a) (hx : x ≤ 1) (hx' : x' ≤ 1) (hy : y ≤ 1)
    (hz : z ≤ 1) (hne : x ≠ x') :
    (x = 0 ∧ x' = 1) ↔ 0 < ((wtF_tF0 a x y z : ℤ) - wtF_tF0 a x' y z) +
      (((if x = 0 then 2 * a else 0 : ℕ) : ℤ) - ((if x' = 0 then 2 * a else 0 : ℕ) : ℤ)) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : x' = 0 ∨ x' = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
  simp [wtF_tF0] at * <;> omega

theorem wtF_kA0 (a x x' y z y2 d2 : ℕ) (ha : 11 ≤ a) (hx : x ≤ 1) (hx' : x' ≤ 1) (hy : y ≤ 1)
    (hz : z ≤ 1) (hy2 : y2 ≤ 1) (hd2 : d2 ≤ 2) (hne : x ≠ x') (v : d2 = 2 → y2 = 0) :
    ((x = 0 ∧ x' = 1 ∧ (y2, d2) ∈ ([(0, 2), (1, 0)] : List (ℕ × ℕ))) ∨
      (x = 1 ∧ x' = 0 ∧ (y2, d2) ∈ ([(0, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)))) ↔
      0 < ((wtF_tF0 a x y z : ℤ) - wtF_tF0 a x' y z) +
        ((wtF_tU (2 * a) x y2 d2 : ℤ) - wtF_tU (2 * a) x' y2 d2) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : x' = 0 ∨ x' = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
  rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
  rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2) with rfl | rfl | rfl <;>
  simp [wtF_tF0, wtF_tU] at * <;> omega

theorem wtF_kAmid (b x y y' d y2 d2 : ℕ) (hb : 11 ≤ b) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (hd : d ≤ 1) (hy2 : y2 ≤ 1) (hd2 : d2 ≤ 2) (hne : y ≠ y') (v : d2 = 2 → y2 = 0) :
    ((y = 0 ∧ y' = 1 ∧ (y2, d2) ∈ ([(0, 2), (1, 0)] : List (ℕ × ℕ))) ∨
      (y = 1 ∧ y' = 0 ∧ (y2, d2) ∈ ([(0, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)))) ↔
      0 < ((wtF_tU b x y d : ℤ) - wtF_tU b x y' d) +
        ((wtF_tU (2 * b) y y2 d2 : ℤ) - wtF_tU (2 * b) y' y2 d2) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
  rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
  rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2) with rfl | rfl | rfl <;>
  simp [wtF_tU] at * <;> omega

theorem wtF_kAtop (b x y y' d : ℕ) (hb : 11 ≤ b) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (hd : d ≤ 1) (hne : y ≠ y') :
    (y = 0 ∧ y' = 1) ↔ 0 < ((wtF_tU b x y d : ℤ) - wtF_tU b x y' d) +
      (((if y = 0 then 2 * b else 0 : ℕ) : ℤ) - ((if y' = 0 then 2 * b else 0 : ℕ) : ℤ)) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
  simp [wtF_tU] at * <;> omega

theorem wtF_kB1 (a x y y' z : ℕ) (ha : 11 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (hz : z ≤ 1) (hne : y ≠ y') :
    ((y = 0 ∧ y' = 1 ∧ z = 1) ∨ (y = 1 ∧ y' = 0 ∧ z = 0)) ↔
      0 < (wtF_tF0 a x y z : ℤ) - wtF_tF0 a x y' z := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
  simp [wtF_tF0] at * <;> omega

theorem wtF_kB0 (c x y y' z y2 e2 : ℕ) (hc : 4 ≤ c) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (hz : z ≤ 1) (hy2 : y2 ≤ 1) (he2 : e2 ≤ 4) (hne : y ≠ y')
    (v1 : e2 = 3 ∨ e2 = 4 → y2 = 1) (v2 : e2 = 2 → ¬ (y = 1 ∧ y2 = 0))
    (v2' : e2 = 2 → ¬ (y' = 1 ∧ y2 = 0)) :
    ((y = 0 ∧ y' = 1 ∧ z = 1) ∨ (y = 1 ∧ y' = 0 ∧ z = 0)) ↔
      0 < ((wtF_tF0 (4 * c + 3) x y z : ℤ) - wtF_tF0 (4 * c + 3) x y' z) +
        ((wtF_tL c y y2 e2 : ℤ) - wtF_tL c y' y2 e2) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
  rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
  rcases (by omega : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4) with rfl | rfl | rfl | rfl | rfl <;>
  simp [wtF_tF0, wtF_tL] at * <;> omega

theorem wtF_kBmid (c x y y' e y2 e2 : ℕ) (hc : 4 ≤ c) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (he : e ≤ 4) (hy2 : y2 ≤ 1) (he2 : e2 ≤ 4) (hne : y ≠ y')
    (w1 : e = 3 ∨ e = 4 → y = 1) (w1' : e = 3 ∨ e = 4 → y' = 1)
    (w2 : e = 2 → ¬ (x = 1 ∧ y = 0)) (w2' : e = 2 → ¬ (x = 1 ∧ y' = 0))
    (v1 : e2 = 3 ∨ e2 = 4 → y2 = 1) (v2 : e2 = 2 → ¬ (y = 1 ∧ y2 = 0))
    (v2' : e2 = 2 → ¬ (y' = 1 ∧ y2 = 0)) :
    ((y = 0 ∧ y' = 1 ∧ e = 2) ∨ (y = 1 ∧ y' = 0 ∧ (e = 0 ∨ e = 1))) ↔
      0 < ((wtF_tL (2 * c) x y e : ℤ) - wtF_tL (2 * c) x y' e) +
        ((wtF_tL c y y2 e2 : ℤ) - wtF_tL c y' y2 e2) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
  rcases (by omega : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4) with rfl | rfl | rfl | rfl | rfl <;>
  simp [wtF_tL] at * <;> omega

theorem wtF_kBtop (x y y' e : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : y' ≤ 1)
    (he : e ≤ 4) (hne : y ≠ y')
    (w1 : e = 3 ∨ e = 4 → y = 1) (w1' : e = 3 ∨ e = 4 → y' = 1)
    (w2 : e = 2 → ¬ (x = 1 ∧ y = 0)) (w2' : e = 2 → ¬ (x = 1 ∧ y' = 0)) :
    ((y = 0 ∧ y' = 1 ∧ e = 2) ∨ (y = 1 ∧ y' = 0 ∧ (e = 0 ∨ e = 1))) ↔
      0 < (wtF_tL 4 x y e : ℤ) - wtF_tL 4 x y' e := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
  rcases (by omega : y' = 0 ∨ y' = 1) with rfl | rfl <;>
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
  simp [wtF_tL] at * <;> omega

/-! ### Assembly -/

theorem wtF_bd {n : ℕ} {s : Var → ℕ} (hsA : IsAssignment n s) (w : Var) (hw : w.Exists n) :
    s w < w.numValues := (hsA w).1 hw

theorem wtF_lay_val (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hsA : IsAssignment n s)
    (hsV : ValidStates n s) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
    wtF_lay n s i = wtF_tU (bW n i) (s (.A (i - 1))) (s (.A i)) (s (.D i)) +
      wtF_tL (cW n i) (s (.B (i - 1))) (s (.B i)) (s (.E i)) := by
  unfold wtF_lay; rw [wtF_Uv n hn s hsA hsV i h1 h2, wtF_Lv n hn s hsA hsV i h1 h2]

theorem wtF_lay_congr (n : ℕ) (s t : Var → ℕ) (i : ℕ) (h1 : s (.A (i - 1)) = t (.A (i - 1)))
    (h2 : s (.A i) = t (.A i)) (h3 : s (.D i) = t (.D i)) (h4 : s (.B (i - 1)) = t (.B (i - 1)))
    (h5 : s (.B i) = t (.B i)) (h6 : s (.E i) = t (.E i)) : wtF_lay n s i = wtF_lay n t i := by
  unfold wtF_lay; rw [wtF_up_congr s t i h1 h2 h3, wtF_lo_congr s t i h4 h5 h6]

theorem wtF_bW_succ (n i : ℕ) : bW n (i + 1) = 2 * bW n i := by
  unfold bW; rw [pow_succ]; ring

theorem wtF_cW_succ (n i : ℕ) (h : i + 1 ≤ n) : cW n i = 2 * cW n (i + 1) := by
  unfold cW
  rw [show n + 1 - i = (n + 1 - (i + 1)) + 1 by omega, pow_succ]; ring

theorem wtF_aConst_cW (n : ℕ) (hn : 1 ≤ n) : aConst n = 4 * cW n 1 + 3 := by
  unfold aConst cW; rw [show n + 1 - 1 = n by omega, pow_add]; ring

theorem wtF_bW_one (n : ℕ) : bW n 1 = 2 * aConst n := by unfold bW; ring

theorem wtF_core (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) (hsA : IsAssignment n s)
    (hsV : ValidStates n s) (htA : IsAssignment n t) (htV : ValidStates n t) (v : Var)
    (hv : s v ≠ t v) (hw : ∀ w, w ≠ v → s w = t w) :
    edgeSetWeight (weight n) (tourOf n t) < edgeSetWeight (weight n) (tourOf n s) ↔
      Table5 n s v (s v) (t v) := by
  have key : ∀ (K a b c a' b' c' : ℕ), K + a' + b' + c' < K + a + b + c ↔
      0 < ((a : ℤ) - a') + ((b : ℤ) - b') + ((c : ℤ) - c') := by intros; omega
  rw [wtF_weight n hn s hsA hsV, wtF_weight n hn t htA htV, key, Iff.comm]
  have hex : v.Exists n := by
    by_contra h; exact hv (by rw [(hsA v).2 h, (htA v).2 h])
  have ha := wtF_aConst_ge n hn
  cases v with
  | C0 =>
    have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) =
        (wtF_tF0 (aConst n) (s (.A 0)) (s (.B 0)) (s .C0) : ℤ) -
          wtF_tF0 (aConst n) (s (.A 0)) (s (.B 0)) (t .C0) := by
      rw [wtF_F0v n hn s hsA, wtF_F0v n hn t htA, ← hw (.A 0) (by simp), ← hw (.B 0) (by simp)]
    have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
        ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) = 0 := by
      push_cast
      exact wtF_sum0 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k))
        (fun k _ => wtF_lay_congr n s t (1 + k) (hw _ (by simp)) (hw _ (by simp))
        (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)))
    have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
      rw [wtF_Cn_congr n s t (hw _ (by simp)) (hw _ (by simp))]; ring
    rw [hF0, hSm, hFn, add_zero, add_zero]
    simp only [Table5]
    have b1 := wtF_bd hsA (.A 0) (by simp [Var.Exists]; omega)
    have b2 := wtF_bd hsA (.B 0) (by simp [Var.Exists]; omega)
    have b3 := wtF_bd hsA .C0 (by simp [Var.Exists])
    have b4 := wtF_bd htA .C0 (by simp [Var.Exists])
    simp only [Var.numValues] at b1 b2 b3 b4
    exact (wtF_kC0 (aConst n) (s (.A 0)) (s (.B 0)) (s .C0) (t .C0) ha (by omega) (by omega) (by omega) (by omega) hv)
  | D j =>
    simp only [Var.Exists] at hex
    obtain ⟨hj1, hj2⟩ := hex
    have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) = 0 := by
      rw [wtF_F0_congr s t (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp))]; ring
    have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
      rw [wtF_Cn_congr n s t (hw _ (by simp)) (hw _ (by simp))]; ring
    have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
        ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
        (wtF_tU (bW n j) (s (.A (j - 1))) (s (.A j)) (s (.D j)) : ℤ) -
          wtF_tU (bW n j) (s (.A (j - 1))) (s (.A j)) (t (.D j)) := by
      push_cast
      rw [wtF_sum1 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) (j - 1)
        (by omega) (fun k _ hk => wtF_lay_congr n s t (1 + k)
        (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp; omega)) (hw _ (by simp))
        (hw _ (by simp)) (hw _ (by simp)))]
      rw [show 1 + (j - 1) = j by omega, wtF_lay_val n hn s hsA hsV j hj1 hj2,
        wtF_lay_val n hn t htA htV j hj1 hj2, ← hw (.A (j - 1)) (by simp), ← hw (.A j) (by simp),
        ← hw (.B (j - 1)) (by simp), ← hw (.B j) (by simp), ← hw (.E j) (by simp)]
      push_cast; ring
    rw [hF0, hSm, hFn, add_zero, zero_add]
    simp only [Table5]
    have b1 := wtF_bd hsA (.A (j - 1)) (by simp [Var.Exists]; omega)
    have b2 := wtF_bd hsA (.A j) (by simp [Var.Exists]; omega)
    have b3 := wtF_bd hsA (.D j) (by simp [Var.Exists]; omega)
    have b4 := wtF_bd htA (.D j) (by simp [Var.Exists]; omega)
    simp only [Var.numValues] at b1 b2 b3 b4
    have v1 := (hsV j hj1 hj2).2.1
    have v2 := (htV j hj1 hj2).2.1
    rw [← hw (.A j) (by simp)] at v2
    exact (wtF_kD (bW n j) (s (.A (j - 1))) (s (.A j)) (s (.D j)) (t (.D j)) (wtF_bW_ge n j hn) (by omega) (by omega) (by omega) (by omega) hv
      v1 v2)
  | E j =>
    simp only [Var.Exists] at hex
    obtain ⟨hj1, hj2⟩ := hex
    have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) = 0 := by
      rw [wtF_F0_congr s t (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp))]; ring
    have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
      rw [wtF_Cn_congr n s t (hw _ (by simp)) (hw _ (by simp))]; ring
    have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
        ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
        (wtF_tL (cW n j) (s (.B (j - 1))) (s (.B j)) (s (.E j)) : ℤ) -
          wtF_tL (cW n j) (s (.B (j - 1))) (s (.B j)) (t (.E j)) := by
      push_cast
      rw [wtF_sum1 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) (j - 1)
        (by omega) (fun k _ hk => wtF_lay_congr n s t (1 + k)
        (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp))
        (hw _ (by simp)) (hw _ (by simp; omega)))]
      rw [show 1 + (j - 1) = j by omega, wtF_lay_val n hn s hsA hsV j hj1 hj2,
        wtF_lay_val n hn t htA htV j hj1 hj2, ← hw (.A (j - 1)) (by simp), ← hw (.A j) (by simp),
        ← hw (.B (j - 1)) (by simp), ← hw (.B j) (by simp), ← hw (.D j) (by simp)]
      push_cast; ring
    rw [hF0, hSm, hFn, add_zero, zero_add]
    simp only [Table5]
    have b1 := wtF_bd hsA (.B (j - 1)) (by simp [Var.Exists]; omega)
    have b2 := wtF_bd hsA (.B j) (by simp [Var.Exists]; omega)
    have b3 := wtF_bd hsA (.E j) (by simp [Var.Exists]; omega)
    have b4 := wtF_bd htA (.E j) (by simp [Var.Exists]; omega)
    simp only [Var.numValues] at b1 b2 b3 b4
    obtain ⟨-, -, v3, v4⟩ := hsV j hj1 hj2
    obtain ⟨-, -, w3, w4⟩ := htV j hj1 hj2
    rw [← hw (.B j) (by simp), ← hw (.B (j - 1)) (by simp)] at w3
    rw [← hw (.B j) (by simp)] at w4
    exact (wtF_kE (cW n j) (s (.B (j - 1))) (s (.B j)) (s (.E j)) (t (.E j)) (wtF_cW_ge n j hj2) (by omega) (by omega) (by omega) (by omega) hv
      v4 (fun h hc => v3 h (by rw [hc.1, hc.2])) w4 (fun h hc => w3 h (by rw [hc.1, hc.2])))
  | A j =>
    simp only [Var.Exists] at hex
    have bA := wtF_bd hsA (.A j) (by simp [Var.Exists]; omega)
    have bA' := wtF_bd htA (.A j) (by simp [Var.Exists]; omega)
    simp only [Var.numValues] at bA bA'
    rcases (by omega : n = 1 ∨ (2 ≤ n ∧ j = 0) ∨ (1 ≤ j ∧ j + 1 < n) ∨ (1 ≤ j ∧ j + 1 = n))
      with hc | ⟨hc, rfl⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · -- n = 1
      subst hc
      obtain rfl : j = 0 := by omega
      have hF0 : (↑(wtF_sum 1 (pairsF0 s)) : ℤ) - ↑(wtF_sum 1 (pairsF0 t)) =
          (wtF_tF0 (aConst 1) (s (.A 0)) (s (.B 0)) (s .C0) : ℤ) -
            wtF_tF0 (aConst 1) (t (.A 0)) (s (.B 0)) (s .C0) := by
        rw [wtF_F0v 1 hn s hsA, wtF_F0v 1 hn t htA, ← hw (.B 0) (by simp), ← hw .C0 (by simp)]
      have hSm : (↑(∑ k ∈ Finset.range (1 - 1), wtF_lay 1 s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (1 - 1), wtF_lay 1 t (1 + k)) = 0 := by simp
      have hFn : (↑(wtF_sum 1 (wtF_Cn 1 s)) : ℤ) - ↑(wtF_sum 1 (wtF_Cn 1 t)) =
          ((if s (.A 0) = 0 then 2 * aConst 1 else 0 : ℕ) : ℤ) -
            ((if t (.A 0) = 0 then 2 * aConst 1 else 0 : ℕ) : ℤ) := by
        rw [wtF_Fn 1 hn s, wtF_Fn 1 hn t]
        simp only [Nat.sub_self, pow_one, mul_comm (aConst 1) 2]
      rw [hF0, hSm, hFn, add_zero]
      have hT : Table5 1 s (.A 0) (s (.A 0)) (t (.A 0)) ↔ (s (.A 0) = 0 ∧ t (.A 0) = 1) := by
        simp [Table5]
      rw [hT]
      have b2 := wtF_bd hsA (.B 0) (by simp [Var.Exists])
      have b3 := wtF_bd hsA .C0 (by simp [Var.Exists])
      simp only [Var.numValues] at b2 b3
      exact wtF_kA1 (aConst 1) (s (.A 0)) (t (.A 0)) (s (.B 0)) (s .C0) ha (by omega) (by omega)
        (by omega) (by omega) hv
    · -- j = 0, n ≥ 2
      have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) =
          (wtF_tF0 (aConst n) (s (.A 0)) (s (.B 0)) (s .C0) : ℤ) -
            wtF_tF0 (aConst n) (t (.A 0)) (s (.B 0)) (s .C0) := by
        rw [wtF_F0v n hn s hsA, wtF_F0v n hn t htA, ← hw (.B 0) (by simp), ← hw .C0 (by simp)]
      have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
        rw [wtF_Cn_congr n s t (hw _ (by simp; omega)) (hw _ (by simp))]; ring
      have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
          (wtF_tU (2 * aConst n) (s (.A 0)) (s (.A 1)) (s (.D 1)) : ℤ) -
            wtF_tU (2 * aConst n) (t (.A 0)) (s (.A 1)) (s (.D 1)) := by
        push_cast
        rw [wtF_sum1 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) 0
          (by omega) (fun k _ hk => wtF_lay_congr n s t (1 + k)
          (hw _ (by simp; omega)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp))
          (hw _ (by simp)) (hw _ (by simp)))]
        rw [show 1 + 0 = 1 from rfl, wtF_lay_val n hn s hsA hsV 1 le_rfl (by omega),
          wtF_lay_val n hn t htA htV 1 le_rfl (by omega), show (1 : ℕ) - 1 = 0 from rfl,
          ← hw (.A 1) (by simp), ← hw (.D 1) (by simp), ← hw (.B 0) (by simp),
          ← hw (.B 1) (by simp), ← hw (.E 1) (by simp), wtF_bW_one]
        push_cast; ring
      rw [hF0, hSm, hFn, add_zero]
      have h1 : ¬ (0 = n - 1) := by omega
      have h2 : 0 < n - 1 := by omega
      simp only [Table5, h1, h2, false_and, true_and, false_or, zero_add]
      have b1 := wtF_bd hsA (.A 1) (by simp [Var.Exists]; omega)
      have b2 := wtF_bd hsA (.B 0) (by simp [Var.Exists]; omega)
      have b3 := wtF_bd hsA .C0 (by simp [Var.Exists])
      have b4 := wtF_bd hsA (.D 1) (by simp [Var.Exists]; omega)
      simp only [Var.numValues] at b1 b2 b3 b4
      exact wtF_kA0 (aConst n) (s (.A 0)) (t (.A 0)) (s (.B 0)) (s .C0) (s (.A 1)) (s (.D 1)) ha
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hv
        (hsV 1 le_rfl (by omega)).2.1
    · -- middle
      have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) = 0 := by
        rw [wtF_F0_congr s t (hw _ (by simp; omega)) (hw _ (by simp)) (hw _ (by simp))]; ring
      have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
        rw [wtF_Cn_congr n s t (hw _ (by simp; omega)) (hw _ (by simp))]; ring
      have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
          ((wtF_tU (bW n j) (s (.A (j - 1))) (s (.A j)) (s (.D j)) : ℤ) -
            wtF_tU (bW n j) (s (.A (j - 1))) (t (.A j)) (s (.D j))) +
          ((wtF_tU (2 * bW n j) (s (.A j)) (s (.A (j + 1))) (s (.D (j + 1))) : ℤ) -
            wtF_tU (2 * bW n j) (t (.A j)) (s (.A (j + 1))) (s (.D (j + 1)))) := by
        push_cast
        rw [wtF_sum2 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) (j - 1) j
          (by omega) (by omega) (by omega) (fun k _ hk hk' => wtF_lay_congr n s t (1 + k)
          (hw _ (by simp; omega)) (hw _ (by simp; omega)) (hw _ (by simp)) (hw _ (by simp))
          (hw _ (by simp)) (hw _ (by simp)))]
        rw [show 1 + (j - 1) = j by omega, show 1 + j = j + 1 by omega,
          wtF_lay_val n hn s hsA hsV j hj1 (by omega), wtF_lay_val n hn t htA htV j hj1 (by omega),
          wtF_lay_val n hn s hsA hsV (j + 1) (by omega) hj2,
          wtF_lay_val n hn t htA htV (j + 1) (by omega) hj2, show j + 1 - 1 = j by omega,
          ← hw (.A (j - 1)) (by simp; omega), ← hw (.D j) (by simp),
          ← hw (.A (j + 1)) (by simp), ← hw (.D (j + 1)) (by simp),
          ← hw (.B (j - 1)) (by simp), ← hw (.B j) (by simp), ← hw (.E j) (by simp),
          ← hw (.B (j + 1)) (by simp), ← hw (.E (j + 1)) (by simp), wtF_bW_succ]
        push_cast; ring
      rw [hF0, hSm, hFn, add_zero, zero_add]
      have h1 : ¬ (j = n - 1) := by omega
      have h2 : j < n - 1 := by omega
      simp only [Table5, h1, h2, false_and, true_and, false_or]
      have b1 := wtF_bd hsA (.A (j - 1)) (by simp [Var.Exists]; omega)
      have b2 := wtF_bd hsA (.D j) (by simp [Var.Exists]; omega)
      have b3 := wtF_bd hsA (.A (j + 1)) (by simp [Var.Exists]; omega)
      have b4 := wtF_bd hsA (.D (j + 1)) (by simp [Var.Exists]; omega)
      simp only [Var.numValues] at b1 b2 b3 b4
      have v1 := (hsV j hj1 (by omega)).2.1
      have v2 := (htV j hj1 (by omega)).2.1
      rw [← hw (.D j) (by simp)] at v2
      exact wtF_kAmid (bW n j) (s (.A (j - 1))) (s (.A j)) (t (.A j)) (s (.D j)) (s (.A (j + 1)))
        (s (.D (j + 1))) (wtF_bW_ge n j hn) (by omega) (by omega) (by omega)
        (by by_contra hh; have := v1 (by omega); have := v2 (by omega); omega)
        (by omega) (by omega) hv (hsV (j + 1) (by omega) hj2).2.1
    · -- top
      subst hj2
      have hF0 : (↑(wtF_sum (j + 1) (pairsF0 s)) : ℤ) - ↑(wtF_sum (j + 1) (pairsF0 t)) = 0 := by
        rw [wtF_F0_congr s t (hw _ (by simp; omega)) (hw _ (by simp)) (hw _ (by simp))]; ring
      have hFn : (↑(wtF_sum (j + 1) (wtF_Cn (j + 1) s)) : ℤ) - ↑(wtF_sum (j + 1) (wtF_Cn (j + 1) t)) =
          ((if s (.A j) = 0 then 2 * bW (j + 1) j else 0 : ℕ) : ℤ) -
            ((if t (.A j) = 0 then 2 * bW (j + 1) j else 0 : ℕ) : ℤ) := by
        rw [wtF_Fn (j + 1) hn s, wtF_Fn (j + 1) hn t, Nat.add_sub_cancel,
          show aConst (j + 1) * 2 ^ (j + 1) = 2 * bW (j + 1) j by unfold bW; rw [pow_succ]; ring]
      have hSm : (↑(∑ k ∈ Finset.range (j + 1 - 1), wtF_lay (j + 1) s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (j + 1 - 1), wtF_lay (j + 1) t (1 + k)) =
          (wtF_tU (bW (j + 1) j) (s (.A (j - 1))) (s (.A j)) (s (.D j)) : ℤ) -
            wtF_tU (bW (j + 1) j) (s (.A (j - 1))) (t (.A j)) (s (.D j)) := by
        push_cast
        rw [wtF_sum1 j (fun k => wtF_lay (j + 1) s (1 + k))
          (fun k => wtF_lay (j + 1) t (1 + k)) (j - 1)
          (by omega) (fun k hk hk' => wtF_lay_congr (j + 1) s t (1 + k)
          (hw _ (by simp; omega)) (hw _ (by simp; omega)) (hw _ (by simp)) (hw _ (by simp))
          (hw _ (by simp)) (hw _ (by simp)))]
        rw [show 1 + (j - 1) = j by omega,
          wtF_lay_val (j + 1) hn s hsA hsV j hj1 (by omega),
          wtF_lay_val (j + 1) hn t htA htV j hj1 (by omega),
          ← hw (.A (j - 1)) (by simp; omega), ← hw (.D j) (by simp),
          ← hw (.B (j - 1)) (by simp), ← hw (.B j) (by simp), ← hw (.E j) (by simp)]
        push_cast; ring
      rw [hF0, hSm, hFn, zero_add]
      simp only [Table5, Nat.add_sub_cancel, lt_self_iff_false, false_and, true_and, or_false]
      have b1 := wtF_bd hsA (.A (j - 1)) (by simp [Var.Exists] <;> omega)
      have b2 := wtF_bd hsA (.D j) (by simp [Var.Exists]; omega)
      simp only [Var.numValues] at b1 b2
      have v1 := (hsV j hj1 (by omega)).2.1
      have v2 := (htV j hj1 (by omega)).2.1
      rw [← hw (.D j) (by simp)] at v2
      exact wtF_kAtop (bW (j + 1) j) (s (.A (j - 1))) (s (.A j)) (t (.A j)) (s (.D j))
        (wtF_bW_ge (j + 1) j hn) (by omega) (by omega) (by omega)
        (by by_contra hh; have := v1 (by omega); have := v2 (by omega); omega) hv
  | B j =>
    simp only [Var.Exists] at hex
    have bB := wtF_bd hsA (.B j) (by simp [Var.Exists]; omega)
    have bB' := wtF_bd htA (.B j) (by simp [Var.Exists]; omega)
    simp only [Var.numValues] at bB bB'
    rcases (by omega : n = 1 ∨ (2 ≤ n ∧ j = 0) ∨ (1 ≤ j ∧ j + 1 < n) ∨ (1 ≤ j ∧ j + 1 = n))
      with hc | ⟨hc, rfl⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · -- n = 1
      subst hc
      obtain rfl : j = 0 := by omega
      have hF0 : (↑(wtF_sum 1 (pairsF0 s)) : ℤ) - ↑(wtF_sum 1 (pairsF0 t)) =
          (wtF_tF0 (aConst 1) (s (.A 0)) (s (.B 0)) (s .C0) : ℤ) -
            wtF_tF0 (aConst 1) (s (.A 0)) (t (.B 0)) (s .C0) := by
        rw [wtF_F0v 1 hn s hsA, wtF_F0v 1 hn t htA, ← hw (.A 0) (by simp), ← hw .C0 (by simp)]
      have hSm : (↑(∑ k ∈ Finset.range (1 - 1), wtF_lay 1 s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (1 - 1), wtF_lay 1 t (1 + k)) = 0 := by simp
      have hFn : (↑(wtF_sum 1 (wtF_Cn 1 s)) : ℤ) - ↑(wtF_sum 1 (wtF_Cn 1 t)) = 0 := by
        rw [wtF_Fn 1 hn s, wtF_Fn 1 hn t, ← hw (.A (1 - 1)) (by simp)]; ring
      rw [hF0, hSm, hFn, add_zero, add_zero]
      have hT : Table5 1 s (.B 0) (s (.B 0)) (t (.B 0)) ↔
          ((s (.B 0) = 0 ∧ t (.B 0) = 1 ∧ s .C0 = 1) ∨ (s (.B 0) = 1 ∧ t (.B 0) = 0 ∧ s .C0 = 0)) := by
        simp [Table5]
      rw [hT]
      have b2 := wtF_bd hsA (.A 0) (by simp [Var.Exists])
      have b3 := wtF_bd hsA .C0 (by simp [Var.Exists])
      simp only [Var.numValues] at b2 b3
      exact wtF_kB1 (aConst 1) (s (.A 0)) (s (.B 0)) (t (.B 0)) (s .C0) ha (by omega) (by omega)
        (by omega) (by omega) hv
    · -- j = 0, n ≥ 2
      have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) =
          (wtF_tF0 (4 * cW n 1 + 3) (s (.A 0)) (s (.B 0)) (s .C0) : ℤ) -
            wtF_tF0 (4 * cW n 1 + 3) (s (.A 0)) (t (.B 0)) (s .C0) := by
        rw [wtF_F0v n hn s hsA, wtF_F0v n hn t htA, ← hw (.A 0) (by simp), ← hw .C0 (by simp),
          wtF_aConst_cW n hn]
      have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
        rw [wtF_Cn_congr n s t (hw _ (by simp)) (hw _ (by simp; omega))]; ring
      have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
          (wtF_tL (cW n 1) (s (.B 0)) (s (.B 1)) (s (.E 1)) : ℤ) -
            wtF_tL (cW n 1) (t (.B 0)) (s (.B 1)) (s (.E 1)) := by
        push_cast
        rw [wtF_sum1 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) 0
          (by omega) (fun k _ hk => wtF_lay_congr n s t (1 + k)
          (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp; omega))
          (hw _ (by simp)) (hw _ (by simp)))]
        rw [show 1 + 0 = 1 from rfl, wtF_lay_val n hn s hsA hsV 1 le_rfl (by omega),
          wtF_lay_val n hn t htA htV 1 le_rfl (by omega), show (1 : ℕ) - 1 = 0 from rfl,
          ← hw (.A 1) (by simp), ← hw (.D 1) (by simp), ← hw (.A 0) (by simp),
          ← hw (.B 1) (by simp), ← hw (.E 1) (by simp)]
        push_cast; ring
      rw [hF0, hSm, hFn, add_zero]
      have h0 : ¬ (1 ≤ (0 : ℕ)) := by omega
      simp only [Table5, h0, false_and, or_false, true_and, eq_self_iff_true]
      have b1 := wtF_bd hsA (.B 1) (by simp [Var.Exists]; omega)
      have b2 := wtF_bd hsA (.A 0) (by simp [Var.Exists]; omega)
      have b3 := wtF_bd hsA .C0 (by simp [Var.Exists])
      have b4 := wtF_bd hsA (.E 1) (by simp [Var.Exists]; omega)
      simp only [Var.numValues] at b1 b2 b3 b4
      obtain ⟨-, -, v3, v4⟩ := hsV 1 le_rfl (by omega)
      obtain ⟨-, -, w3, -⟩ := htV 1 le_rfl (by omega)
      rw [← hw (.E 1) (by simp), ← hw (.B 1) (by simp)] at w3
      exact wtF_kB0 (cW n 1) (s (.A 0)) (s (.B 0)) (t (.B 0)) (s .C0) (s (.B 1)) (s (.E 1))
        (wtF_cW_ge n 1 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hv v4 (fun h hc => v3 h (by rw [show (1 : ℕ) - 1 = 0 from rfl, hc.1, hc.2]))
        (fun h hc => w3 h (by rw [show (1 : ℕ) - 1 = 0 from rfl, hc.1, hc.2]))
    · -- middle
      have hF0 : (↑(wtF_sum n (pairsF0 s)) : ℤ) - ↑(wtF_sum n (pairsF0 t)) = 0 := by
        rw [wtF_F0_congr s t (hw _ (by simp)) (hw _ (by simp; omega)) (hw _ (by simp))]; ring
      have hFn : (↑(wtF_sum n (wtF_Cn n s)) : ℤ) - ↑(wtF_sum n (wtF_Cn n t)) = 0 := by
        rw [wtF_Cn_congr n s t (hw _ (by simp)) (hw _ (by simp; omega))]; ring
      have hSm : (↑(∑ k ∈ Finset.range (n - 1), wtF_lay n s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (n - 1), wtF_lay n t (1 + k)) =
          ((wtF_tL (2 * cW n (j + 1)) (s (.B (j - 1))) (s (.B j)) (s (.E j)) : ℤ) -
            wtF_tL (2 * cW n (j + 1)) (s (.B (j - 1))) (t (.B j)) (s (.E j))) +
          ((wtF_tL (cW n (j + 1)) (s (.B j)) (s (.B (j + 1))) (s (.E (j + 1))) : ℤ) -
            wtF_tL (cW n (j + 1)) (t (.B j)) (s (.B (j + 1))) (s (.E (j + 1)))) := by
        push_cast
        rw [wtF_sum2 (n - 1) (fun k => wtF_lay n s (1 + k)) (fun k => wtF_lay n t (1 + k)) (j - 1) j
          (by omega) (by omega) (by omega) (fun k _ hk hk' => wtF_lay_congr n s t (1 + k)
          (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp; omega))
          (hw _ (by simp; omega)) (hw _ (by simp)))]
        rw [show 1 + (j - 1) = j by omega, show 1 + j = j + 1 by omega,
          wtF_lay_val n hn s hsA hsV j hj1 (by omega), wtF_lay_val n hn t htA htV j hj1 (by omega),
          wtF_lay_val n hn s hsA hsV (j + 1) (by omega) hj2,
          wtF_lay_val n hn t htA htV (j + 1) (by omega) hj2, show j + 1 - 1 = j by omega,
          ← hw (.B (j - 1)) (by simp; omega), ← hw (.E j) (by simp),
          ← hw (.B (j + 1)) (by simp), ← hw (.E (j + 1)) (by simp),
          ← hw (.A (j - 1)) (by simp), ← hw (.A j) (by simp), ← hw (.D j) (by simp),
          ← hw (.A (j + 1)) (by simp), ← hw (.D (j + 1)) (by simp), wtF_cW_succ n j (by omega)]
        push_cast; ring
      rw [hF0, hSm, hFn, add_zero, zero_add]
      have h1 : ¬ (j = 0) := by omega
      simp only [Table5, h1, hj1, false_and, true_and, false_or]
      have b1 := wtF_bd hsA (.B (j - 1)) (by simp [Var.Exists]; omega)
      have b2 := wtF_bd hsA (.E j) (by simp [Var.Exists]; omega)
      have b3 := wtF_bd hsA (.B (j + 1)) (by simp [Var.Exists]; omega)
      have b4 := wtF_bd hsA (.E (j + 1)) (by simp [Var.Exists]; omega)
      simp only [Var.numValues] at b1 b2 b3 b4
      obtain ⟨-, -, v3, v4⟩ := hsV j hj1 (by omega)
      obtain ⟨-, -, w3, w4⟩ := htV j hj1 (by omega)
      rw [← hw (.E j) (by simp), ← hw (.B (j - 1)) (by simp; omega)] at w3
      rw [← hw (.E j) (by simp)] at w4
      obtain ⟨-, -, x3, x4⟩ := hsV (j + 1) (by omega) hj2
      obtain ⟨-, -, y3, -⟩ := htV (j + 1) (by omega) hj2
      rw [show j + 1 - 1 = j by omega] at x3 y3
      rw [← hw (.E (j + 1)) (by simp), ← hw (.B (j + 1)) (by simp)] at y3
      exact wtF_kBmid (cW n (j + 1)) (s (.B (j - 1))) (s (.B j)) (t (.B j)) (s (.E j))
        (s (.B (j + 1))) (s (.E (j + 1))) (wtF_cW_ge n (j + 1) hj2) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hv v4 w4
        (fun h hc => v3 h (by rw [hc.1, hc.2])) (fun h hc => w3 h (by rw [hc.1, hc.2])) x4
        (fun h hc => x3 h (by rw [hc.1, hc.2])) (fun h hc => y3 h (by rw [hc.1, hc.2]))
    · -- top
      subst hj2
      have hF0 : (↑(wtF_sum (j + 1) (pairsF0 s)) : ℤ) - ↑(wtF_sum (j + 1) (pairsF0 t)) = 0 := by
        rw [wtF_F0_congr s t (hw _ (by simp)) (hw _ (by simp; omega)) (hw _ (by simp))]; ring
      have hFn : (↑(wtF_sum (j + 1) (wtF_Cn (j + 1) s)) : ℤ) -
          ↑(wtF_sum (j + 1) (wtF_Cn (j + 1) t)) = 0 := by
        rw [wtF_Fn (j + 1) hn s, wtF_Fn (j + 1) hn t, ← hw (.A (j + 1 - 1)) (by simp)]; ring
      have hSm : (↑(∑ k ∈ Finset.range (j + 1 - 1), wtF_lay (j + 1) s (1 + k)) : ℤ) -
          ↑(∑ k ∈ Finset.range (j + 1 - 1), wtF_lay (j + 1) t (1 + k)) =
          (wtF_tL 4 (s (.B (j - 1))) (s (.B j)) (s (.E j)) : ℤ) -
            wtF_tL 4 (s (.B (j - 1))) (t (.B j)) (s (.E j)) := by
        push_cast
        rw [wtF_sum1 j (fun k => wtF_lay (j + 1) s (1 + k))
          (fun k => wtF_lay (j + 1) t (1 + k)) (j - 1)
          (by omega) (fun k hk hk' => wtF_lay_congr (j + 1) s t (1 + k)
          (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp; omega))
          (hw _ (by simp; omega)) (hw _ (by simp)))]
        rw [show 1 + (j - 1) = j by omega,
          wtF_lay_val (j + 1) hn s hsA hsV j hj1 (by omega),
          wtF_lay_val (j + 1) hn t htA htV j hj1 (by omega),
          ← hw (.B (j - 1)) (by simp; omega), ← hw (.E j) (by simp),
          ← hw (.A (j - 1)) (by simp), ← hw (.A j) (by simp), ← hw (.D j) (by simp),
          show cW (j + 1) j = 4 by unfold cW; rw [show j + 1 + 1 - j = 2 by omega]; norm_num]
        push_cast; ring
      rw [hF0, hSm, hFn, add_zero, zero_add]
      have h1 : ¬ (j = 0) := by omega
      simp only [Table5, h1, hj1, false_and, true_and, false_or]
      have b1 := wtF_bd hsA (.B (j - 1)) (by simp [Var.Exists] <;> omega)
      have b2 := wtF_bd hsA (.E j) (by simp [Var.Exists] <;> omega)
      simp only [Var.numValues] at b1 b2
      obtain ⟨-, -, v3, v4⟩ := hsV j hj1 (by omega)
      obtain ⟨-, -, w3, w4⟩ := htV j hj1 (by omega)
      rw [← hw (.E j) (by simp), ← hw (.B (j - 1)) (by simp; omega)] at w3
      rw [← hw (.E j) (by simp)] at w4
      exact wtF_kBtop (s (.B (j - 1))) (s (.B j)) (t (.B j)) (s (.E j)) (by omega) (by omega)
        (by omega) (by omega) hv v4 w4
        (fun h hc => v3 h (by rw [hc.1, hc.2])) (fun h hc => w3 h (by rw [hc.1, hc.2]))


theorem lemma_12_proof (n : ℕ) (hn : 1 ≤ n) (τ σ : (space n).Sol) (hσ : σ ∈ (space n).Nbr τ) (v : Var)
    (hv : statesOf n τ.1 v ≠ statesOf n σ.1 v)
    (hw : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w) :
    (space n).IsImprovingMove τ σ ↔
      Table5 n (statesOf n τ.1) v (statesOf n τ.1 v) (statesOf n σ.1 v) := by
  obtain ⟨hsA, hsV, hsE⟩ := tour_structure n hn τ.1 τ.2
  obtain ⟨htA, htV, htE⟩ := tour_structure n hn σ.1 σ.2
  have hc := wtF_core n hn _ _ hsA hsV htA htV v hv hw
  rw [hsE, htE] at hc
  rw [← hc]
  simp only [SearchSpace.IsImprovingMove, SearchSpace.gain, space, tspSpace, true_and,
    if_true, sub_pos, Nat.cast_lt]
  exact ⟨fun h => h.2, fun h => ⟨hσ, h⟩⟩

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (τ σ : (space n).Sol) (hσ : σ ∈ (space n).Nbr τ) (v : Var)
    (hv : statesOf n τ.1 v ≠ statesOf n σ.1 v)
    (hw : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w) :
    (space n).IsImprovingMove τ σ ↔
      Table5 n (statesOf n τ.1) v (statesOf n τ.1 v) (statesOf n σ.1 v) := by
  apply TwoOptAllExp.TSP.lemma_12_proof <;> assumption
