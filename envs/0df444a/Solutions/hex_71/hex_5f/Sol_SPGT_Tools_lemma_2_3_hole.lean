-- Prove2me | solution 1 for SPGT.Tools.lemma_2_3_hole
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:43.308819+00:00
-- url     : https://prove2.me/submissions/5089996a-2933-431d-a4c5-3371465c7a1d

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
open StrongPerfectGraph.Main SPGT SPGT.RR
namespace TOOLSAux
section L
variable {V : Type*}
structure RimHole (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) : Prop where
  four : 4 ≤ n
  per : ∀ t, c (t + n) = c t
  inj : ∀ a b, c a = c b → a % n = b % n
  adj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n)
theorem RimHole.mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (t : ℕ) :
    c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.per, ih]
theorem RimHole.shift {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + t)) n := by
  refine ⟨h.four, fun t => by simp only [← Nat.add_assoc, h.per], fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    exact Nat.ModEq.add_left_cancel' s this
  · rw [h.adj]
    have e1 : ((s + a + 1) % n = (s + b) % n) ↔ ((a + 1) % n = b % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    have e2 : ((s + b + 1) % n = (s + a) % n) ↔ ((b + 1) % n = a % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    rw [e1, e2]
theorem mod_succ_eq_iff {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y % n ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rw [Nat.mod_eq_of_lt hy]
  by_cases h : x + 1 = n
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem RimHole.adj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) :
    G.Adj (c x) (c y) ↔ (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) := by
  rw [h.adj, mod_succ_eq_iff hx hy, mod_succ_eq_iff hy hx]; omega
theorem RimHole.inj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) (he : c x = c y) : x = y := by
  have := h.inj _ _ he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem RimHole.ihole {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) :
    IHole G c n := by
  refine ⟨h.four, fun i j hi hj he => h.inj_lt hi hj he, fun i j hi hj => ?_⟩
  rw [h.adj_lt hi hj]; omega
theorem RimHole.ip {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {k : ℕ}
    (hk : k + 2 ≤ n) : IP G c k := by
  refine ⟨fun i j hi hj he => h.inj_lt (by omega) (by omega) he, fun i j hi hj => ?_⟩
  rw [h.adj_lt (by omega) (by omega)]; omega
theorem RimHole.adj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    G.Adj (c (s + x)) (c (s + y)) ↔
      (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) :=
  (h.shift s).adj_lt hx hy
theorem RimHole.inj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) (he : c (s + x) = c (s + y)) : x = y :=
  (h.shift s).inj_lt hx hy he
theorem modeq_iff_zmod {n a b : ℕ} : a % n = b % n ↔ ((a : ZMod n) = (b : ZMod n)) :=
  (ZMod.natCast_eq_natCast_iff' a b n).symm
theorem refl_cast {n : ℕ} (hn : 0 < n) (s a : ℕ) :
    (((s + (n - a % n) : ℕ)) : ZMod n) = (s : ZMod n) - (a : ZMod n) := by
  have hle : a % n ≤ n := (Nat.mod_lt a hn).le
  push_cast [Nat.cast_add, Nat.cast_sub hle]
  rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
theorem RimHole.refl {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + (n - t % n))) n := by
  have hn : 0 < n := by have := h.four; omega
  refine ⟨h.four, fun t => by simp, fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    rw [modeq_iff_zmod, refl_cast hn, refl_cast hn] at this
    rw [modeq_iff_zmod]
    exact (sub_right_inj.mp this)
  · rw [h.adj]
    rw [modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, Nat.cast_succ,
      Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, refl_cast hn, refl_cast hn]
    constructor <;> rintro (h1 | h1)
    · right; linear_combination h1
    · left; linear_combination h1
    · right; linear_combination h1
    · left; linear_combination h1
def rim (cl : List V) (d : V) (t : ℕ) : V := cl.getD (t % cl.length) d
theorem cyc_eq_rim {cl : List V} (hne : cl ≠ []) (d : V) (i t : ℕ) :
    cyc cl i t = some (rim cl d (i + t)) := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold cyc rim
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
theorem rim_lt {cl : List V} (d : V) {t : ℕ} (ht : t < cl.length) :
    rim cl d t = cl[t]'ht := by
  unfold rim; rw [Nat.mod_eq_of_lt ht, List.getD_eq_getElem]
theorem rimHole_of_isHole {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) :
    RimHole G (rim cl d) cl.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hpos : 0 < cl.length := by omega
  refine ⟨h4, fun t => by simp [rim], fun a b hab => ?_, fun a b => ?_⟩
  · unfold rim at hab
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      at hab
    exact (List.Nodup.getElem_inj_iff hnd).mp hab
  · have := hadj ⟨a % cl.length, Nat.mod_lt _ hpos⟩ ⟨b % cl.length, Nat.mod_lt _ hpos⟩
    simp only [List.get_eq_getElem] at this
    unfold rim
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
      this, Nat.mod_add_mod, Nat.mod_add_mod]
theorem mem_iff_rim {cl : List V} (d : V) {v : V} :
    v ∈ cl ↔ ∃ t, t < cl.length ∧ rim cl d t = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, rim_lt d hi⟩
  · rintro ⟨t, ht, rfl⟩
    rw [rim_lt d ht]; exact List.getElem_mem ht
theorem rim_mem {cl : List V} (hne : cl ≠ []) (d : V) (t : ℕ) : rim cl d t ∈ cl := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold rim; rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
theorem idxOf_rim [DecidableEq V] {cl : List V} (hnd : cl.Nodup) (d : V) {t : ℕ} (ht : t < cl.length) :
    cl.idxOf (rim cl d t) = t := by
  rw [rim_lt d ht]; exact List.Nodup.idxOf_getElem hnd t ht
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
noncomputable def yf [Fintype V] (Y : Set V) : Finset V := by classical exact Y.toFinset
@[simp] theorem mem_yf [Fintype V] {Y : Set V} {v : V} : v ∈ yf Y ↔ v ∈ Y := by
  classical
  unfold yf; simp
theorem ac_of_conn {G : SimpleGraph V} [Fintype V] {Y : Set V}
    (hne : Y.Nonempty) (hY : IsConnectedSet Gᶜ Y) : AC G (yf Y) := by
  refine ⟨by obtain ⟨y, hy⟩ := hne; exact ⟨y, by simpa using hy⟩, fun a ha b hb => ?_⟩
  rw [mem_yf] at ha hb
  have hr := hY a ha b hb
  let f : Gᶜ.induce Y →g Hgraph Gᶜ (yf Y) :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
  exact hr.map f
theorem xc_iff {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V} :
    XC G (yf Y) v ↔ v ∉ Y ∧ IsCompleteTo G v Y := by
  unfold XC IsCompleteTo; simp
theorem xc_of {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V}
    (h1 : v ∉ Y) (h2 : IsCompleteTo G v Y) : XC G (yf Y) v := xc_iff.mpr ⟨h1, h2⟩
theorem ecnt_shift (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (s a b : ℕ) :
    ecnt G X (fun t => c (s + t)) a b = ecnt G X c (s + a) (s + b) := by
  unfold ecnt
  rw [show s + a = a + s by ring, show s + b = b + s by ring, ← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_comm t s, Nat.add_assoc]
theorem ecnt_per {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (a b : ℕ) : ecnt G X c (a + n) (b + n) = ecnt G X c a b := by
  unfold ecnt
  rw [← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_right_comm, hper, hper]
theorem ecnt_full {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (s : ℕ) : ecnt G X c s (s + n) = ecnt G X c 0 n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + 1) + ecnt G X c (s + 1) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h2 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + n) + ecnt G X c (s + n) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h3 : ecnt G X c (s + n) (s + n + 1) = ecnt G X c s (s + 1) := by
      have := ecnt_per (G := G) (X := X) hper s (s + 1)
      rw [show s + 1 + n = s + n + 1 by omega] at this; exact this
    rw [show s + 1 + n = s + n + 1 by omega]
    omega
theorem ecnt_le_len (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (a b : ℕ) :
    ecnt G X c a b ≤ b - a := by
  unfold ecnt
  calc _ ≤ ∑ t ∈ Finset.Ico a b, 1 := Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)
    _ = b - a := by simp
section parity
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
theorem h23 (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) :
    ∀ d a, d + 2 ≤ n → XC G X (c a) → XC G X (c (a + d)) →
      (∃ e, d < e ∧ e < n ∧ XC G X (c (a + e))) → ecnt G X c a (a + d) % 2 = d % 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd ha hb ⟨e, he1, he2, he3⟩
    by_cases hm : ∃ m, 0 < m ∧ m < d ∧ XC G X (c (a + m))
    · obtain ⟨m, hm0, hmd, hmX⟩ := hm
      have e1 := ih m hmd a (by omega) ha hmX ⟨e, by omega, he2, he3⟩
      have e2 := ih (d - m) (by omega) (a + m) (by omega) hmX
        (by rw [show a + m + (d - m) = a + d by omega]; exact hb)
        ⟨e - m, by omega, by omega, by rw [show a + m + (e - m) = a + e by omega]; exact he3⟩
      rw [ecnt_split G X c (show a ≤ a + m by omega) (show a + m ≤ a + d by omega)]
      rw [show a + m + (d - m) = a + d by omega] at e2
      omega
    · push Not at hm
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp [ecnt]
        · rw [ecnt_one G X c ⟨ha, hb⟩]
      · have hz : ecnt G X c a (a + d) = 0 := by
          apply ecnt_zero
          intro t ht1 ht2 hh
          by_cases hta : t = a
          · subst hta; exact hm 1 (by omega) (by omega) hh.2
          · exact hm (t - a) (by omega) (by omega) (by rw [show a + (t - a) = t by omega]; exact hh.1)
        rw [hz]
        by_contra hodd
        have hodd' : Odd d := by rw [Nat.odd_iff]; omega
        have hp : IP G (fun t => c (a + t)) d := (hc.shift a).ip hd
        have hout := wonderful hG hX d (fun t => c (a + t)) hp hodd' (fun t _ => hcX _) ha hb
        have hno : ¬ ∃ i, i < d ∧ XC G X (c (a + i)) ∧ XC G X (c (a + (i + 1))) := by
          rintro ⟨i, hi, h1, h2⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hm 1 (by omega) (by omega) h2
          · exact hm i (by omega) hi h1
        obtain ⟨u, hu1, hu2, hu3⟩ := cor21 hG hp hodd' (fun t _ => hcX _) hno hout he3
        rw [hc.adj_win a he2 (by omega)] at hu3
        omega
theorem total_even (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hij1 : (i + 1) % n ≠ j)
    (hji1 : i ≠ (j + 1) % n) (hci : XC G X (c i)) (hci1 : XC G X (c (i + 1)))
    (hcj : XC G X (c j)) (hcj1 : XC G X (c (j + 1))) (s : ℕ) :
    ecnt G X c s (s + n) % 2 = 0 := by
  rw [ecnt_full hc.per s, ← ecnt_full (X := X) (G := G) hc.per i]
  have hn4 := hc.four
  set j' := (j + n - i) % n with hj'
  have hj'n : j' < n := Nat.mod_lt _ (by omega)
  have hmod : (i + j') % n = j % n := by
    rw [hj', Nat.add_mod_mod, show i + (j + n - i) = j + n by omega, Nat.add_mod_right]
  have hcj' : c (i + j') = c j := by rw [← hc.mod (i + j'), hmod, hc.mod]
  have hcj1' : c (i + (j' + 1)) = c (j + 1) := by
    rw [← hc.mod (i + (j' + 1)), ← Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod, hc.mod]
  have h2 : 2 ≤ j' := by
    by_contra hlt
    interval_cases j'
    · apply hij
      have := hmod
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact this
    · apply hij1
      have := hmod
      rw [Nat.mod_eq_of_lt hj] at this; exact this
  have h3 : j' + 2 ≤ n := by
    by_contra hlt
    have hj'e : j' = n - 1 := by omega
    apply hji1
    have := hc.inj _ _ hcj1'
    rw [hj'e, show i + (n - 1 + 1) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
    exact this
  have hXj : XC G X (c (i + j')) := hcj' ▸ hcj
  have hXj1 : XC G X (c (i + (j' + 1))) := hcj1' ▸ hcj1
  have e1 := h23 hG hX hc hcX j' i h3 hci hXj ⟨j' + 1, by omega, by omega, hXj1⟩
  have e2 := h23 hG hX hc hcX (n - j') (i + j') (by omega) hXj
    (by rw [show i + j' + (n - j') = i + n by omega, hc.per]; exact hci)
    ⟨n - j' + 1, by omega, by omega,
      by rw [show i + j' + (n - j' + 1) = (i + 1) + n by omega, hc.per]; exact hci1⟩
  rw [ecnt_split G X c (show i ≤ i + j' by omega) (show i + j' ≤ i + n by omega)]
  rw [show i + j' + (n - j') = i + n by omega] at e2
  have hev : Even n := hc.ihole.even hG.1
  rw [Nat.even_iff] at hev
  omega
end parity
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
end L
section G2
variable {V : Type*}
theorem getD_head {P : List V} {u d : V} (h : P.head? = some u) : P.getD 0 d = u := by
  rw [List.head?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_last {P : List V} {w d : V} (h : P.getLast? = some w) :
    P.getD (P.length - 1) d = w := by
  rw [List.getLast?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_mem {P : List V} {s : ℕ} (d : V) (hs : s < P.length) : P.getD s d ∈ P := by
  rw [getD_eq_getElem' d hs]; exact List.getElem_mem hs
theorem head_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.head? = some (P.getD s d) ↔ s = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem last_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.getLast? = some (P.getD s d) ↔ s + 1 = P.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem prism_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (P : Fin 3 → List V) (hP : IsPrism G P) (i j : Fin 3) :
    Even ((P i).length - 1) ↔ Even ((P j).length - 1) := by
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨hpath, hdisj, hadj⟩ := hP
  obtain ⟨hPi, hli⟩ := hpath i
  obtain ⟨hPj, hlj⟩ := hpath j
  have d : V := (P i).head hPi.1
  have h1 := IP_of_isInducedPath hPi d
  have h2 := (IP_of_isInducedPath hPj d).rev
  have hd : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (P i).getD s d ≠ (P j).getD ((P j).length - 1 - t) d := by
    intro s t hs ht he
    exact hdisj i j hij _ (getD_mem (s := s) d (by omega))
      (he ▸ getD_mem (s := (P j).length - 1 - t) d (by omega))
  have hc : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (G.Adj ((P i).getD s d) ((P j).getD ((P j).length - 1 - t) d) ↔
        ((s = (P i).length - 1 ∧ t = 0) ∨ (s = 0 ∧ t = (P j).length - 1))) := by
    intro s t hs ht
    rw [hadj i j hij _ (getD_mem (s := s) d (by omega)) _
      (getD_mem (s := (P j).length - 1 - t) d (by omega)),
      head_iff hPi.2.1 d (by omega), head_iff hPj.2.1 d (by omega),
      last_iff hPi.2.1 d (by omega), last_iff hPj.2.1 d (by omega)]
    omega
  have hh := hole_of_append h1 h2 hd hc (by omega)
  have := hh.even hG.1
  rw [Nat.even_iff] at this
  rw [Nat.even_iff, Nat.even_iff]
  omega
theorem apex_path {V : Type*} {H : SimpleGraph V} (hB : NoOdd H) (p : List V) (u w z : V)
    (hp : IsInducedPath H p) (hodd : Odd (p.length - 1)) (hu : p.head? = some u)
    (hw : p.getLast? = some w) (hnuw : ¬ H.Adj u w) (hzu : H.Adj z u) (hzw : H.Adj z w)
    (hzp : z ∉ p) (hint : ∀ x ∈ p, x ≠ u → x ≠ w → ¬ H.Adj z x) : False := by
  have hne := hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have d := u
  have hq := IP_of_isInducedPath hp d
  have e0 := getD_head (d := d) hu
  have el := getD_last (d := d) hw
  have hℓ : 2 ≤ p.length - 1 := by
    obtain ⟨r, hr⟩ := hodd
    by_contra hlt
    have : p.length - 1 = 1 := by omega
    apply hnuw
    rw [← e0, ← el, hq.adj 0 _ (by omega) (by omega)]; omega
  have := apex_even hB hq hℓ z (fun t ht he => hzp (he ▸ getD_mem d (by omega)))
    (by rw [e0]; exact hzu) (by rw [el]; exact hzw) (fun t h1 h2 => by
      apply hint _ (getD_mem d (by omega))
      · rw [← e0]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega
      · rw [← el]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega)
  rw [Nat.even_iff] at this; rw [Nat.odd_iff] at hodd; omega
theorem lemma_2_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : Disjoint A B) (v : V)
    (hvA : v ∉ A) (hvB : v ∉ B) (hcB : IsCompleteTo G v B) (haA : IsAnticompleteTo G v A) :
    IsBalanced G A B := by
  refine ⟨fun p a b hp hodd ha hb haB hbB hab hint => ?_,
    fun p a b hp hodd ha hb haA' hbA hab hint => ?_⟩
  · refine apex_path hG.1 p a b v hp hodd ha hb hab (hcB a haB) (hcB b hbB) ?_ ?_
    · intro hv
      by_cases h1 : v = a
      · exact hvB (h1 ▸ haB)
      by_cases h2 : v = b
      · exact hvB (h2 ▸ hbB)
      exact hvA (hint v hv h1 h2)
    · intro x hx h1 h2; exact haA x (hint x hx h1 h2)
  · have hBc : NoOdd Gᶜ := hG.2
    refine apex_path hBc p a b v hp hodd ha hb ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; tauto
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ haA'), haA a haA'⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ hbA), haA b hbA⟩
    · intro hv
      by_cases h1 : v = a
      · exact hvA (h1 ▸ haA')
      by_cases h2 : v = b
      · exact hvA (h2 ▸ hbA)
      exact hvB (hint v hv h1 h2)
    · intro x hx h1 h2 hh
      rw [SimpleGraph.compl_adj] at hh; exact hh.2 (hcB x (hint x hx h1 h2))
end G2
section G5
variable {V : Type*}
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega
theorem lemma_2_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (v : V) (a : Fin 3 → V)
    (P : Fin 3 → List V) (hP : ∀ i, IsInducedPath G (P i)) (ha : ∀ i, (P i).head? = some (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hv : ∀ i, ∃ x ∈ P i, G.Adj v x) :
    ∃ i j, i ≠ j ∧ G.Adj v (a i) ∧ G.Adj v (a j) := by
  have hamem : ∀ i, a i ∈ P i := fun i => List.mem_of_mem_head? (ha i)
  have htri : ∀ i j, i ≠ j → G.Adj (a i) (a j) := fun i j hij =>
    (hedge i j hij _ (hamem i) _ (hamem j)).mpr ⟨rfl, rfl⟩
  by_cases hvin : ∃ i, v ∈ P i
  · obtain ⟨i, hi⟩ := hvin
    have key : ∀ j, j ≠ i → v = a i := by
      intro j hji
      obtain ⟨x, hx, hvx⟩ := hv j
      exact ((hedge i j (Ne.symm hji) v hi x hx).mp hvx).1
    rcases fin3_cases i with rfl | rfl | rfl
    · have := key 1 (by decide); subst this
      exact ⟨1, 2, by decide, htri 0 1 (by decide), htri 0 2 (by decide)⟩
    · have := key 0 (by decide); subst this
      exact ⟨0, 2, by decide, htri 1 0 (by decide), htri 1 2 (by decide)⟩
    · have := key 0 (by decide); subst this
      exact ⟨0, 1, by decide, htri 2 0 (by decide), htri 2 1 (by decide)⟩
  push Not at hvin
  have hpos : ∀ i, 0 < (P i).length := fun i => List.length_pos_iff.mpr (hP i).1
  let p : Fin 3 → ℕ → V := fun i t => (P i).getD t (a i)
  let k : Fin 3 → ℕ := fun i => (P i).length - 1
  have hp0 : ∀ i, p i 0 = a i := fun i => getD_head (ha i)
  have hmem : ∀ i t, t ≤ k i → p i t ∈ P i := fun i t ht => getD_mem _ (by simp only [k] at ht; have := hpos i; omega)
  have hai : ∀ i t, t ≤ k i → (p i t = a i ↔ t = 0) := by
    intro i t ht
    have h := head_iff (hP i).2.1 (a i) (s := t) (by simp only [k] at ht; have := hpos i; omega)
    rw [ha i, Option.some_inj] at h
    simp only [p]; rw [eq_comm]; exact h
  obtain ⟨i, j, hij, h1, h2⟩ := link_triangle hG v p k (fun i => IP_of_isInducedPath (hP i) (a i))
    (fun i t ht he => hvin i (he ▸ hmem i t ht))
    (fun i j hij s t hs ht he => hdisj i j hij _ (hmem i s hs) (he ▸ hmem j t ht))
    (fun i j hij s t hs ht => by
      rw [hedge i j hij _ (hmem i s hs) _ (hmem j t ht), hai i s hs, hai j t ht])
    (fun i => by
      obtain ⟨x, hx, hvx⟩ := hv i
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      exact ⟨t, by simp only [k]; omega, by simp only [p]; rw [getD_eq_getElem' _ ht]; exact hvx⟩)
  exact ⟨i, j, hij, hp0 i ▸ h1, hp0 j ▸ h2⟩
theorem ecnt_card [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (p : ℕ → V) (i j : ℕ) :
    ecnt G X p i j = {t | i ≤ t ∧ t < j ∧ XC G X (p t) ∧ XC G X (p (t + 1))}.ncard := by
  classical
  have e : {t | i ≤ t ∧ t < j ∧ XC G X (p t) ∧ XC G X (p (t + 1))} =
      ↑((Finset.Ico i j).filter (fun t => XC G X (p t) ∧ XC G X (p (t + 1)))) := by
    ext t; simp [and_assoc]
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  rfl
theorem lemma_2_3_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X)
    (i j : ℕ) (hij : i ≤ j) (hj : j < P.length)
    (hi' : ∀ v, P[i]? = some v → IsCompleteTo G v X)
    (hj' : ∀ v, P[j]? = some v → IsCompleteTo G v X) :
    ({t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = (j - i) % 2) ∨
      (∀ t v, P[t]? = some v → IsCompleteTo G v X → t = i ∨ t = j) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  obtain ⟨d⟩ : Nonempty V := ⟨P[0]⟩
  set p := fun t => P.getD t d with hpdef
  have hPt : ∀ t, t < P.length → P[t]? = some (p t) := fun t ht => getElem?_getD_of_lt d ht
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    have e : {t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧
        IsCompleteTo G u X ∧ IsCompleteTo G w X} = ↑(Finset.Ico i j) := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, p t, p (t + 1), hPt t (by omega), hPt (t + 1) (by omega),
          fun x hx => by simp [hXe] at hx, fun x hx => by simp [hXe] at hx⟩
    rw [e, Set.ncard_coe_finset, Nat.card_Ico]
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP d
  have hpX : ∀ t, t ≤ P.length - 1 → p t ∉ yf X := fun t ht => by
    rw [mem_yf]; exact hPX _ (getD_mem d (by omega))
  have hxc : ∀ t, t < P.length → (XC G (yf X) (p t) ↔ IsCompleteTo G (p t) X) := by
    intro t ht; rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨hPX _ (getD_mem d ht), h⟩⟩
  have hXi : XC G (yf X) (p i) := (hxc i (by omega)).mpr (hi' _ (hPt i (by omega)))
  have hXj : XC G (yf X) (p j) := (hxc j hj).mpr (hj' _ (hPt j hj))
  have hS : {t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧
      IsCompleteTo G u X ∧ IsCompleteTo G w X}.ncard = ecnt G (yf X) p i j := by
    rw [ecnt_card]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, u, w, hu, hw, hu', hw'⟩
      rw [hPt t (by omega), Option.some_inj] at hu
      rw [hPt (t + 1) (by omega), Option.some_inj] at hw
      subst hu hw
      exact ⟨h1, h2, (hxc t (by omega)).mpr hu', (hxc (t + 1) (by omega)).mpr hw'⟩
    · rintro ⟨h1, h2, hu, hw⟩
      exact ⟨h1, h2, _, _, hPt t (by omega), hPt (t + 1) (by omega),
        ((hxc t (by omega)).mp hu), ((hxc (t + 1) (by omega)).mp hw)⟩
  have hW := wonderful_WH hG hAC
  rcases Nat.eq_or_lt_of_le hij with hij' | hij'
  · left; subst hij'
    rw [hS]; simp [ecnt]
  by_cases hout : ∃ t, t ≤ P.length - 1 ∧ XC G (yf X) (p t) ∧ (t < i ∨ j < t)
  · left; rw [hS]
    exact cor23_gen hG hW hp hpX (j - i) i j rfl hij' (by omega) hXi hXj hout
  by_cases hmid : ∃ m, i < m ∧ m < j ∧ XC G (yf X) (p m)
  · left; rw [hS]
    obtain ⟨m, hm1, hm2, hmX⟩ := hmid
    have e1 := cor23_gen hG hW hp hpX (m - i) i m rfl hm1 (by omega) hXi hmX
      ⟨j, by omega, hXj, Or.inr hm2⟩
    have e2 := cor23_gen hG hW hp hpX (j - m) m j rfl hm2 (by omega) hmX hXj
      ⟨i, by omega, hXi, Or.inl hm1⟩
    change ecnt G (yf X) p i m % 2 = (m - i) % 2 at e1
    change ecnt G (yf X) p m j % 2 = (j - m) % 2 at e2
    rw [ecnt_split G _ p hm1.le hm2.le]
    omega
  · right
    intro t v hv hvX
    have ht : t < P.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hv; exact absurd hv (by simp)
    rw [hPt t ht, Option.some_inj] at hv; subst hv
    have := (hxc t ht).mpr hvX
    by_contra hne
    rcases Nat.lt_or_ge t i with h1 | h1
    · exact hout ⟨t, by omega, this, Or.inl h1⟩
    rcases Nat.lt_or_ge j t with h2 | h2
    · exact hout ⟨t, by omega, this, Or.inr h2⟩
    exact hmid ⟨t, by omega, by omega, this⟩
end G5
section G6
variable {V : Type*}
theorem rim_parity {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ} (hG : IsBerge G)
    (hAC : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) (k : ℕ) (hk : k < n)
    (h0 : XC G X (c 0)) (hkX : XC G X (c k)) :
    ecnt G X c 0 k % 2 = k % 2 ∨ ∀ t, t < n → XC G X (c t) → t = 0 ∨ t = k := by
  by_cases hex : ∃ t, t < n ∧ XC G X (c t) ∧ t ≠ 0 ∧ t ≠ k
  · left
    obtain ⟨t, htn, htX, ht0, htk⟩ := hex
    rcases Nat.lt_or_ge k t with hkt | hkt
    · have := h23 hG hAC hc hcX k 0 (by omega) (by simpa using h0) (by simpa using hkX)
        ⟨t, hkt, htn, by simpa using htX⟩
      simpa using this
    · have e1 := h23 hG hAC hc hcX t 0 (by omega) (by simpa using h0) (by simpa using htX)
        ⟨k, by omega, hk, by simpa using hkX⟩
      have e2 := h23 hG hAC hc hcX (k - t) t (by omega) htX
        (by rw [show t + (k - t) = k by omega]; exact hkX)
        ⟨n - t, by omega, by omega, by
          rw [show t + (n - t) = 0 + n by omega, hc.per]; exact h0⟩
      simp only [zero_add] at e1
      rw [show t + (k - t) = k by omega] at e2
      rw [ecnt_split G X c (show 0 ≤ t by omega) (show t ≤ k by omega)]
      omega
  · right
    intro t htn htX
    by_contra h
    exact hex ⟨t, htn, htX, by omega, by omega⟩
theorem lemma_2_3_hole {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (C : List V) (hC : IsHole G C) (hCX : ∀ v ∈ C, v ∉ X)
    (i k : ℕ) (hi : i < C.length) (hk : k < C.length)
    (hi' : ∀ v, cyc C i 0 = some v → IsCompleteTo G v X)
    (hk' : ∀ v, cyc C i k = some v → IsCompleteTo G v X) :
    ({t | t < k ∧ ∃ u w, cyc C i t = some u ∧ cyc C i (t + 1) = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = k % 2) ∨
      (∀ t v, t < C.length → cyc C i t = some v → IsCompleteTo G v X → t = 0 ∨ t = k) := by
  have hne : C ≠ [] := by intro h; have := hC.1; simp [h] at this
  obtain ⟨d⟩ : Nonempty V := ⟨C.head hne⟩
  set c : ℕ → V := fun t => rim C d (i + t) with hcdef
  have hc : RimHole G c C.length := (rimHole_of_isHole hC d).shift i
  have hcyc : ∀ t, cyc C i t = some (c t) := fun t => cyc_eq_rim hne d i t
  have hcC : ∀ t, c t ∈ C := fun t => rim_mem hne d _
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    have e : {t | t < k ∧ ∃ u w, cyc C i t = some u ∧ cyc C i (t + 1) = some w ∧
        IsCompleteTo G u X ∧ IsCompleteTo G w X} = ↑(Finset.range k) := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h1
        exact ⟨h1, c t, c (t + 1), hcyc t, hcyc (t + 1),
          fun x hx => by simp [hXe] at hx, fun x hx => by simp [hXe] at hx⟩
    rw [e, Set.ncard_coe_finset, Finset.card_range]
  have hAC := ac_of_conn hXne hX
  have hcX : ∀ t, c t ∉ yf X := fun t => by rw [mem_yf]; exact hCX _ (hcC t)
  have hxc : ∀ t, (XC G (yf X) (c t) ↔ IsCompleteTo G (c t) X) := by
    intro t; rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨hCX _ (hcC t), h⟩⟩
  have hS : {t | t < k ∧ ∃ u w, cyc C i t = some u ∧ cyc C i (t + 1) = some w ∧
      IsCompleteTo G u X ∧ IsCompleteTo G w X}.ncard = ecnt G (yf X) c 0 k := by
    rw [ecnt_card]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq, hcyc, Option.some_inj, zero_le, true_and]
    rw [hxc, hxc]
    constructor
    · rintro ⟨h1, u, w, rfl, rfl, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, _, _, rfl, rfl, h2, h3⟩
  rcases rim_parity hG hAC hc hcX k hk ((hxc 0).mpr (hi' _ (hcyc 0)))
      ((hxc k).mpr (hk' _ (hcyc k))) with h | h
  · left; rw [hS]; exact h
  · right
    intro t v ht hv hvX
    rw [hcyc, Option.some_inj] at hv; subst hv
    exact h t ht ((hxc t).mpr hvX)
theorem lemma_2_3_hole_even {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (C : List V) (hC : IsHole G C) (hCX : ∀ v ∈ C, v ∉ X) :
    Even {t | t < C.length ∧ ∃ u w, cyc C t 0 = some u ∧ cyc C t 1 = some w ∧
        IsCompleteTo G u X ∧ IsCompleteTo G w X}.ncard ∨
      (∃ u w, G.Adj u w ∧ ∀ v ∈ C, IsCompleteTo G v X ↔ v = u ∨ v = w) := by
  have hne : C ≠ [] := by intro h; have := hC.1; simp [h] at this
  obtain ⟨d⟩ : Nonempty V := ⟨C.head hne⟩
  set n := C.length with hn
  set c : ℕ → V := rim C d with hcdef
  have hc : RimHole G c n := rimHole_of_isHole hC d
  have hn4 := hc.four
  have hcyc : ∀ t s, cyc C t s = some (c (t + s)) := fun t s => cyc_eq_rim hne d t s
  have hcC : ∀ t, c t ∈ C := fun t => rim_mem hne d _
  have hev : Even n := hG.1 C hC
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    have e : {t | t < n ∧ ∃ u w, cyc C t 0 = some u ∧ cyc C t 1 = some w ∧
        IsCompleteTo G u X ∧ IsCompleteTo G w X} = ↑(Finset.range n) := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h1
        exact ⟨h1, _, _, hcyc t 0, hcyc t 1,
          fun x hx => by simp [hXe] at hx, fun x hx => by simp [hXe] at hx⟩
    rw [e, Set.ncard_coe_finset, Finset.card_range]; exact hev
  have hAC := ac_of_conn hXne hX
  have hcX : ∀ t, c t ∉ yf X := fun t => by rw [mem_yf]; exact hCX _ (hcC t)
  have hxc : ∀ t, (XC G (yf X) (c t) ↔ IsCompleteTo G (c t) X) := by
    intro t; rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨hCX _ (hcC t), h⟩⟩
  have hS : {t | t < n ∧ ∃ u w, cyc C t 0 = some u ∧ cyc C t 1 = some w ∧
      IsCompleteTo G u X ∧ IsCompleteTo G w X}.ncard = ecnt G (yf X) c 0 n := by
    rw [ecnt_card]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq, hcyc, Option.some_inj, zero_le, true_and, add_zero]
    rw [hxc, hxc]
    constructor
    · rintro ⟨h1, u, w, rfl, rfl, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, _, _, rfl, rfl, h2, h3⟩
  by_cases hed : ∃ s, s < n ∧ XC G (yf X) (c s) ∧ XC G (yf X) (c (s + 1))
  · obtain ⟨s, hsn, hs1, hs2⟩ := hed
    set c' : ℕ → V := fun t => c (s + 1 + t) with hc'def
    have hc' : RimHole G c' n := hc.shift (s + 1)
    have hc'X : ∀ t, c' t ∉ yf X := fun t => hcX _
    have hc'0 : c' 0 = c (s + 1) := rfl
    have hc'l : c' (n - 1) = c s := by
      show c (s + 1 + (n - 1)) = c s
      rw [show s + 1 + (n - 1) = s + n by omega, hc.per]
    have hc'n : c' n = c (s + 1) := by
      show c (s + 1 + n) = c (s + 1); rw [hc.per]
    rcases rim_parity hG hAC hc' hc'X (n - 1) (by omega) (hc'0 ▸ hs2) (hc'l ▸ hs1) with h | h
    · left
      have e1 := ecnt_full (G := G) (X := yf X) hc.per (s + 1)
      have e2 := ecnt_shift G (yf X) c (s + 1) 0 n
      rw [add_zero] at e2
      rw [hS, ← e1, ← e2]
      change Even (ecnt G (yf X) c' 0 n)
      have hlast : ecnt G (yf X) c' (n - 1) n = 1 := by
        have := ecnt_one G (yf X) c' (i := n - 1) ⟨hc'l ▸ hs1, by
          rw [show n - 1 + 1 = n by omega, hc'n]; exact hs2⟩
        rwa [show n - 1 + 1 = n by omega] at this
      rw [ecnt_split G (yf X) c' (show 0 ≤ n - 1 by omega) (show n - 1 ≤ n by omega), hlast]
      rw [Nat.even_iff]; rw [Nat.even_iff] at hev
      omega
    · right
      refine ⟨c s, c (s + 1), ?_, fun v hv => ⟨fun hvX => ?_, fun hvX => ?_⟩⟩
      · rw [hc.adj]; left; rfl
      · obtain ⟨r, hr, rfl⟩ := (mem_iff_rim d).mp hv
        change IsCompleteTo G (c r) X at hvX
        have hXr := (hxc r).mpr hvX
        obtain ⟨t', ht', he⟩ : ∃ t', t' < n ∧ c' t' = c r := by
          rcases Nat.lt_or_ge (s + 1) n with h1 | h1
          · rcases Nat.lt_or_ge r (s + 1) with h2 | h2
            · refine ⟨r + n - (s + 1), by omega, ?_⟩
              show c (s + 1 + (r + n - (s + 1))) = c r
              rw [show s + 1 + (r + n - (s + 1)) = r + n by omega, hc.per]
            · exact ⟨r - (s + 1), by omega, by
                show c (s + 1 + (r - (s + 1))) = c r
                rw [show s + 1 + (r - (s + 1)) = r by omega]⟩
          · refine ⟨r, hr, ?_⟩
            show c (s + 1 + r) = c r
            rw [show s + 1 + r = r + n by omega, hc.per]
        rcases h t' ht' (he ▸ hXr) with h0 | h0
        · subst h0; right; exact he.symm
        · subst h0; left; exact he.symm.trans hc'l
      · rcases hvX with rfl | rfl
        · exact (xc_iff.mp hs1).2
        · exact (xc_iff.mp hs2).2
  · left
    push Not at hed
    rw [hS, ecnt_zero G (yf X) c (fun t _ htn hh => hed t htn hh.1 hh.2)]
    exact ⟨0, rfl⟩
end G6
end TOOLSAux
open TOOLSAux
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (C : List V) (hC : IsHole G C) (hCX : ∀ v ∈ C, v ∉ X)
    (i k : ℕ) (hi : i < C.length) (hk : k < C.length)
    (hi' : ∀ v, cyc C i 0 = some v → IsCompleteTo G v X)
    (hk' : ∀ v, cyc C i k = some v → IsCompleteTo G v X) :
    ({t | t < k ∧ ∃ u w, cyc C i t = some u ∧ cyc C i (t + 1) = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = k % 2) ∨
      (∀ t v, t < C.length → cyc C i t = some v → IsCompleteTo G v X → t = 0 ∨ t = k) := by
  apply TOOLSAux.lemma_2_3_hole <;> assumption
