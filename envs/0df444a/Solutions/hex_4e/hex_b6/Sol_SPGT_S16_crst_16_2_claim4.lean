-- Prove2me | solution 1 for SPGT.S16.crst_16_2_claim4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:34:16.477851+00:00
-- url     : https://prove2.me/submissions/3e116214-eddf-4854-929e-6df0bf41f516

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_98.hex_ae.Thm_SPGT_S14_crst_13_6_long
import Theorems.hex_3c.hex_d3.Thm_SPGT_S16_crst_15_3
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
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
theorem rec_iff {G : SimpleGraph V} {cl : List V} (hne : cl ≠ []) (d : V) (Y : Set V) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      IsCompleteTo G (rim cl d k) Y ∧ IsCompleteTo G (rim cl d (k + 1)) Y := by
  unfold RimEdgeComplete
  constructor
  · intro h
    exact ⟨h 0 (by omega) _ (by rw [cyc_eq_rim hne d, Nat.add_zero]), h 1 le_rfl _ (by rw [cyc_eq_rim hne d])⟩
  · rintro ⟨h0, h1⟩ t ht u hu
    rw [cyc_eq_rim hne d] at hu
    cases hu
    interval_cases t
    · simpa using h0
    · exact h1
theorem rec_iff_xc {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      XC G (yf Y) (rim cl d k) ∧ XC G (yf Y) (rim cl d (k + 1)) := by
  rw [rec_iff hne d, xc_iff, xc_iff]
  have h1 := hY _ (rim_mem hne d k)
  have h2 := hY _ (rim_mem hne d (k + 1))
  tauto
theorem arcCount_eq {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (i dd : ℕ) :
    arcCount G cl Y i dd = ecnt G (yf Y) (rim cl d) i (i + dd) := by
  classical
  unfold arcCount ecnt
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range, show i + dd - i = dd by omega]
  apply Finset.sum_congr rfl
  intro t _
  have := rec_iff_xc (G := G) hne d hY (i + t)
  by_cases h : RimEdgeComplete G cl Y (i + t)
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
section wheel
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem wh_ne_nil (hW : IsWheel G cl Y) : cl ≠ [] := by
  intro h; have := hW.2.1; simp [h] at this
theorem wh_rimHole (hW : IsWheel G cl Y) (d : V) : RimHole G (rim cl d) cl.length :=
  rimHole_of_isHole hW.1 d
theorem wh_ac (hW : IsWheel G cl Y) : AC G (yf Y) := ac_of_conn hW.2.2.1 hW.2.2.2.1
theorem wh_notX (hW : IsWheel G cl Y) (d : V) (t : ℕ) : rim cl d t ∉ yf Y := by
  rw [mem_yf]; exact hW.2.2.2.2.1 _ (rim_mem (wh_ne_nil hW) d t)
theorem wh_total_even (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (s : ℕ) :
    ecnt G (yf Y) (rim cl d) s (s + cl.length) % 2 = 0 := by
  obtain ⟨h1, h6, hYn, hYc, hYd, i, j, hi, hj, hij, hij1, hji1, hri, hrj⟩ := hW
  have hne : cl ≠ [] := by intro h; simp [h] at h6
  rw [rec_iff_xc hne d hYd] at hri hrj
  exact total_even hG (ac_of_conn hYn hYc) (rimHole_of_isHole h1 d)
    (fun t => by rw [mem_yf]; exact hYd _ (rim_mem hne d t)) hi hj hij hij1 hji1
    hri.1 hri.2 hrj.1 hrj.2 s
theorem wh_swp_iff [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hx : x < cl.length) (hy : y < cl.length) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hne := wh_ne_nil hW
  have hnd := hW.1.2.1
  have hYd := hW.2.2.2.2.1
  have hc := wh_rimHole hW d
  unfold SameWheelParity
  rw [idxOf_rim hnd d hx, idxOf_rim hnd d hy, arcCount_eq hne d hYd, arcCount_eq hne d hYd]
  have htot := wh_total_even hG hW d 0
  simp only [Nat.zero_add] at htot
  generalize hn : cl.length = n at *
  have key : ∀ a b, a < n → b < n → a ≤ b →
      ((Even (ecnt G (yf Y) (rim cl d) a (a + (b + n - a) % n)) ∨
        Even (ecnt G (yf Y) (rim cl d) b (b + (a + n - b) % n))) ↔
      ecnt G (yf Y) (rim cl d) 0 a % 2 = ecnt G (yf Y) (rim cl d) 0 b % 2) := by
    intro a b ha hb hab
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; simp [ecnt]
    · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (show a + n - b < n by omega), show a + (b - a) = b by omega,
        show b + (a + n - b) = a + n by omega]
      have e1 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le a) h.le
      have e2 := ecnt_split G (yf Y) (rim cl d) h.le (show b ≤ n by omega)
      have e3 := ecnt_split G (yf Y) (rim cl d) (show b ≤ n by omega) (show n ≤ a + n by omega)
      have e4 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le b) (show b ≤ n by omega)
      have e5 := ecnt_per (G := G) (X := yf Y) hc.per 0 a
      rw [Nat.zero_add] at e5
      simp only [Nat.even_iff]
      omega
  rcases le_total x y with hxy | hxy
  · exact key x y hx hy hxy
  · rw [or_comm, eq_comm]; exact key y x hy hx hxy
end wheel
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_mod (L : List V) (d : V) (t : ℕ) : rim L d (t % L.length) = rim L d t := by
  unfold rim; rw [Nat.mod_mod]
theorem rim_add_mod (L : List V) (d : V) (a t : ℕ) :
    rim L d (a % L.length + t) = rim L d (a + t) := by
  unfold rim; rw [Nat.mod_add_mod]
theorem rim_per (L : List V) (d : V) (t : ℕ) : rim L d (t + L.length) = rim L d t := by
  unfold rim; rw [Nat.add_mod_right]
theorem conn_insert {H : SimpleGraph V} {Y : Set V} (hY : IsConnectedSet H Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : H.Adj v y0) : IsConnectedSet H (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : H.induce Y →g H.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (H.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (H.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem isWheel_of_odd {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) :
    IsWheel G cl Y := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨i, j, hi, hj, a, b, c', _, e, f⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, i, j, hi, hj, a, b, c', e, f⟩
theorem odd_seg_of {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) (d : V) :
    ∃ s k, s < cl.length ∧ Odd k ∧ k + 2 ≤ cl.length ∧
      (∀ t, t ≤ k → IsCompleteTo G (rim cl d (s + t)) Y) ∧
      ¬ IsCompleteTo G (rim cl d (s + cl.length - 1)) Y ∧
      ¬ IsCompleteTo G (rim cl d (s + k + 1)) Y := by
  have hne : cl ≠ [] := by intro h'; have := h.2.1; simp [h'] at this
  obtain ⟨_, _, _, _, _, _, s, k, hs, hk, hkn, hseg, hpre, hpost⟩ := h
  refine ⟨s, k, hs, hk, hkn, fun t ht => hseg t ht _ (cyc_eq_rim hne d s t), fun hc => hpre _
    (by rw [cyc_eq_rim hne d, Nat.add_sub_assoc (by omega)]) hc, fun hc => hpost _
    (by rw [cyc_eq_rim hne d, Nat.add_assoc]) hc⟩
theorem disj_mod {n i j : ℕ} (hi : i < n) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + n) :
    j % n < n ∧ i ≠ j % n ∧ (i + 1) % n ≠ j % n ∧ i ≠ (j % n + 1) % n ∧
      (i + 1) % n ≠ (j % n + 1) % n := by
  have hn : 0 < n := by omega
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [Nat.mod_eq_of_lt hjn]
    refine ⟨hjn, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjn]) <;> split_ifs <;> omega
  · have hj' : j % n = j - n := by
      rw [show j = (j - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hj']
    have hjl : j - n < n := by omega
    refine ⟨hjl, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjl]) <;> split_ifs <;> omega
theorem isOddWheel_mk {G : SimpleGraph V} {L : List V} {Y : Set V} (hL : IsHole G L)
    (h6 : 6 ≤ L.length) (hYn : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYd : ∀ x ∈ L, x ∉ Y)
    (d : V) (i j : ℕ) (hi : i < L.length) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + L.length)
    (hci : IsCompleteTo G (rim L d i) Y) (hci1 : IsCompleteTo G (rim L d (i + 1)) Y)
    (hcj : IsCompleteTo G (rim L d j) Y) (hcj1 : IsCompleteTo G (rim L d (j + 1)) Y)
    (s k : ℕ) (hk : Odd k) (hkn : k + 2 ≤ L.length)
    (hseg : ∀ t, t ≤ k → IsCompleteTo G (rim L d (s + t)) Y)
    (hpre : ¬ IsCompleteTo G (rim L d (s + L.length - 1)) Y)
    (hpost : ¬ IsCompleteTo G (rim L d (s + k + 1)) Y) : IsOddWheel G L Y := by
  have hne : L ≠ [] := by intro h'; simp [h'] at h6
  have hpos : 0 < L.length := by omega
  obtain ⟨hjl, d1, d2, d3, d4⟩ := disj_mod hi hij hji
  refine ⟨hL, h6, hYn, hYc, hYd, ⟨i, j % L.length, hi, hjl, d1, d2, d3, d4, ?_, ?_⟩,
    ⟨s % L.length, k, Nat.mod_lt _ hpos, hk, hkn, ?_, ?_, ?_⟩⟩
  · intro t ht x hx
    rw [cyc_eq_rim hne d] at hx; cases hx
    interval_cases t
    · simpa using hci
    · exact hci1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    interval_cases t
    · simpa using hcj
    · exact hcj1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hseg t ht
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpre (by rw [Nat.add_sub_assoc (by omega)]; exact hc)
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpost (by rw [Nat.add_assoc]; exact hc)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section comb
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V}
theorem ecnt_run (s t : ℕ) (hst : s ≤ t) (h : ∀ r, s ≤ r → r ≤ t → XC G X (c r)) :
    ecnt G X c s t = t - s := by
  unfold ecnt
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [if_pos ⟨h r hr.1 (by omega), h (r + 1) (by omega) (by omega)⟩]
theorem per_mod {n : ℕ} (hper : ∀ t, c (t + n) = c t) (t : ℕ) : c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
theorem run_parity : ∀ (m a b : ℕ), b - a = m → a ≤ b → ¬ XC G X (c a) → ¬ XC G X (c b) →
    (∀ s t, a < s → s ≤ t → t < b → (∀ r, s ≤ r → r ≤ t → XC G X (c r)) →
      ¬ XC G X (c (s - 1)) → ¬ XC G X (c (t + 1)) → Even (t - s)) →
    Even (ecnt G X c a b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm hab ha hb H
    by_cases hex : ∃ r, a < r ∧ r < b ∧ XC G X (c r)
    · obtain ⟨s, ⟨hs1, hs2, hs3⟩, hmin⟩ : ∃ s, (a < s ∧ s < b ∧ XC G X (c s)) ∧
          ∀ r, a < r → r < s → ¬ XC G X (c r) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun r h1 h2 hr => Nat.find_min hex h2 ⟨h1, by
          have := Nat.find_spec hex; omega, hr⟩⟩
      have hex2 : ∃ e, s < e ∧ ¬ XC G X (c e) := ⟨b, hs2, hb⟩
      obtain ⟨e, ⟨he1, he2⟩, hemin, heb⟩ : ∃ e, (s < e ∧ ¬ XC G X (c e)) ∧
          (∀ r, s < r → r < e → XC G X (c r)) ∧ e ≤ b :=
        ⟨Nat.find hex2, Nat.find_spec hex2, fun r h1 h2 => by
          by_contra hr; exact Nat.find_min hex2 h2 ⟨h1, hr⟩, Nat.find_min' hex2 ⟨hs2, hb⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
      have hrun : ∀ r, s ≤ r → r ≤ t → XC G X (c r) := by
        intro r h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hs3
        · exact hemin r h (by omega)
      have hev := H s t hs1 (by omega) (by omega) hrun
        (by
          rcases Nat.eq_or_lt_of_le (show a ≤ s - 1 by omega) with h | h
          · rw [← h]; exact ha
          · exact hmin _ h (by omega)) he2
      have e1 := ecnt_split G X c (show a ≤ s by omega) (show s ≤ t by omega)
      have e2 := ecnt_split G X c (show a ≤ t by omega) (show t ≤ t + 1 by omega)
      have e3 := ecnt_split G X c (show a ≤ t + 1 by omega) (show t + 1 ≤ b by omega)
      have z1 : ecnt G X c a s = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hmin r h h2 hh.1
      have z2 : ecnt G X c t (t + 1) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have : r = t := by omega
        subst this; exact he2 hh.2
      have r1 := ecnt_run (G := G) (X := X) (c := c) s t (by omega) hrun
      have ih' := ih (b - (t + 1)) (by omega) (t + 1) b rfl (by omega) he2 hb
        (fun s' t' h1 h2 h3 h4 h5 h6 => H s' t' (by omega) h2 h3 h4 h5 h6)
      rw [e3, e2, e1, z1, z2, r1]
      rcases hev with ⟨x, hx⟩
      rcases ih' with ⟨y, hy⟩
      exact ⟨x + y, by omega⟩
    · push Not at hex
      have : ecnt G X c a b = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hex r h h2 hh.1
      rw [this]; exact ⟨0, rfl⟩
end comb
section scan
variable {G : SimpleGraph V} {X Yf : Finset V} {c : ℕ → V} {v : V} {n : ℕ}
theorem prev_nb (hper : ∀ t, c (t + n) = c t) (hn : 0 < n) (hNb0 : ∃ x0, G.Adj v (c x0))
    (b : ℕ) (hb : n ≤ b) :
    ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧ ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨x0, hx0⟩ := hNb0
  have hex : ∃ j, j < n ∧ G.Adj v (c (b - j)) := by
    refine ⟨(b + n - x0 % n) % n, Nat.mod_lt _ hn, ?_⟩
    have hx := Nat.mod_lt x0 hn
    have hjl := Nat.mod_lt (b + n - x0 % n) hn
    have : (b - (b + n - x0 % n) % n) % n = x0 % n := by
      have h1 : (b - (b + n - x0 % n) % n) + (b + n - x0 % n) % n = b := by omega
      have h2 := Nat.mod_add_div (b + n - x0 % n) n
      have key : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) = ((x0 % n : ℕ) : ZMod n) := by
        have e1 : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) =
            (b : ZMod n) - (((b + n - x0 % n) % n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]
        rw [e1, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
        ring
      rw [ZMod.natCast_eq_natCast_iff'] at key
      rw [key, Nat.mod_mod]
    rw [← per_mod hper, this, per_mod hper]; exact hx0
  refine ⟨b - Nat.find hex, by omega, ?_, (Nat.find_spec hex).2, ?_⟩
  · have := (Nat.find_spec hex).1; omega
  · intro r h1 h2 hr
    have := Nat.find_min hex (show b - r < Nat.find hex by omega)
    exact this ⟨by have := (Nat.find_spec hex).1; omega, by rw [show b - (b - r) = r by omega]; exact hr⟩
theorem next_nb (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (p : ℕ) (hp : G.Adj v (c p)) :
    ∃ q, p < q ∧ q + 2 ≤ p + n ∧ G.Adj v (c q) ∧ ∀ r, p < r → r < q → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨r0, h1, h2, h3⟩ := hnext p hp
  have hex : ∃ j, G.Adj v (c (p + 1 + j)) := ⟨r0 - p - 1, by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3⟩
  have hle : Nat.find hex ≤ r0 - p - 1 :=
    Nat.find_min' hex (by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3)
  refine ⟨p + 1 + Nat.find hex, by omega, by omega, Nat.find_spec hex, ?_⟩
  intro r hr1 hr2 hr
  exact Nat.find_min hex (show r - p - 1 < Nat.find hex by omega)
    (by rw [show p + 1 + (r - p - 1) = r by omega]; exact hr)
theorem scan (hper : ∀ t, c (t + n) = c t) (hn : 0 < n)
    (hXc : ∀ r, XC G X (c r) ↔ XC G Yf (c r) ∧ G.Adj v (c r))
    (hNb0 : ∃ x0, G.Adj v (c x0))
    (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (hA : ∀ p q s t, p ≤ s → s ≤ t → t ≤ q → p + 2 ≤ q → q + 2 ≤ p + n → G.Adj v (c p) →
      G.Adj v (c q) → (∀ r, p < r → r < q → ¬ G.Adj v (c r)) →
      (∀ r, s ≤ r → r ≤ t → XC G Yf (c r)) → (s = p ∨ ¬ XC G Yf (c (s - 1))) →
      (t = q ∨ ¬ XC G Yf (c (t + 1))) → Even (t - s))
    (a k : ℕ) (han : n ≤ a) (hS : ∀ r, a ≤ r → r ≤ a + k → XC G Yf (c r))
    (hpre : ¬ XC G Yf (c (a - 1))) (hpost : ¬ XC G Yf (c (a + k + 1))) :
    ecnt G X c a (a + k) % 2 = k % 2 := by
  classical
  suffices H : ∀ m b, a + k - b = m → a ≤ b → b ≤ a + k → (b = a ∨ G.Adj v (c b)) →
      ecnt G X c b (a + k) % 2 = (a + k - b) % 2 by
    have := H k a (by omega) le_rfl (by omega) (Or.inl rfl)
    rwa [show a + k - a = k by omega] at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hm hab hbk hbn
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : b = a + k := by omega
      subst this; simp [ecnt]
    obtain ⟨p, hpb, hbp, hpN, hpmax⟩ : ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧
        ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
      by_cases hNb : G.Adj v (c b)
      · exact ⟨b, le_rfl, by omega, hNb, fun r h1 h2 => absurd h2 (by omega)⟩
      · exact prev_nb hper hn hNb0 b (by omega)
    obtain ⟨q, hpq, hqn, hqN, hqmin⟩ := next_nb hnext p hpN
    have hpre' : b = p ∨ ¬ XC G Yf (c (b - 1)) := by
      rcases hbn with h | h
      · subst h; exact Or.inr hpre
      · left; by_contra hne; exact hpmax b (by omega) le_rfl h
    by_cases hqk : q ≤ a + k
    · 
      have hbq : b < q := by
        by_contra hh
        exact hpmax q hpq (by omega) hqN
      by_cases hedge : q = b + 1 ∧ G.Adj v (c b)
      · obtain ⟨rfl, hNb⟩ := hedge
        have h1 : ecnt G X c b (b + 1) = 1 :=
          ecnt_one G X c ⟨(hXc b).mpr ⟨hS b hab (by omega), hNb⟩,
            (hXc (b + 1)).mpr ⟨hS (b + 1) (by omega) hqk, hqN⟩⟩
        have ih' := ih (a + k - (b + 1)) (by omega) (b + 1) rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c (show b ≤ b + 1 by omega) hqk, h1]
        omega
      · have hp2 : p + 2 ≤ q := by
          by_contra hh
          have hq1 : q = p + 1 := by omega
          have hbp' : b = p := by omega
          subst hbp'
          exact hedge ⟨hq1, hpN⟩
        have hev := hA p q b q hpb hbq.le le_rfl hp2 hqn hpN hqN hqmin
          (fun r h1 h2 => hS r (by omega) (by omega)) hpre' (Or.inl rfl)
        have z : ecnt G X c b q = 0 := by
          apply ecnt_zero; intro r h1 h2 hh
          have hN1 := ((hXc (r + 1)).mp hh.2).2
          have hN0 := ((hXc r).mp hh.1).2
          by_cases hr : r + 1 < q
          · exact hqmin (r + 1) (by omega) hr hN1
          · have : r + 1 = q := by omega
            by_cases hrb : r = b
            · subst hrb; exact hedge ⟨this.symm, hN0⟩
            · exact (hqmin r (by omega) (by omega)) hN0
        have ih' := ih (a + k - q) (by omega) q rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c hbq.le hqk, z]
        rcases hev with ⟨x, hx⟩
        omega
    · 
      have hp2 : p + 2 ≤ q := by omega
      have hev := hA p q b (a + k) hpb hbk (by omega) hp2 hqn hpN hqN hqmin
        (fun r h1 h2 => hS r (by omega) h2) hpre' (Or.inr hpost)
      have z : ecnt G X c b (a + k) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have hN1 := ((hXc (r + 1)).mp hh.2).2
        exact hqmin (r + 1) (by omega) (by omega) hN1
      rw [z]
      rcases hev with ⟨x, hx⟩
      omega
end scan
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_range_map (h : ℕ → V) (m : ℕ) (d : V) (t : ℕ) (hm : 0 < m) :
    rim ((List.range m).map h) d t = h (t % m) := by
  unfold rim
  simp only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ hm)]
  simp
theorem getElem?_range_map (h : ℕ → V) (m i : ℕ) (x : V)
    (hx : ((List.range m).map h)[i]? = some x) : i < m ∧ h i = x := by
  rw [List.getElem?_map] at hx
  by_cases hi : i < m
  · rw [List.getElem?_range hi] at hx
    simp at hx; exact ⟨hi, hx⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; simp at hx
theorem getElem?_range_map_of_lt (h : ℕ → V) (m i : ℕ) (hi : i < m) :
    ((List.range m).map h)[i]? = some (h i) := by
  rw [List.getElem?_map, List.getElem?_range hi]; rfl
theorem sub_mod_eq {n p q : ℕ} (hpq : p ≤ q) (hq : q < p + n) :
    (q % n + n - p % n) % n = q - p := by
  have hn : 0 < n := by omega
  have h1 : (((q % n + n - p % n : ℕ)) : ZMod n) = ((q - p : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by have := Nat.mod_lt p hn; omega), Nat.cast_sub hpq, Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]
theorem ecnt_congr {G : SimpleGraph V} {X : Finset V} {f g : ℕ → V} {a b : ℕ}
    (h : ∀ r, a ≤ r → r ≤ b → f r = g r) : ecnt G X f a b = ecnt G X g a b := by
  unfold ecnt
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [h r hr.1 (by omega), h (r + 1) (by omega) (by omega)]
theorem rot_idx {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (s t : ℕ) :
    (t + n - s % n) % n < n ∧ c (s + (t + n - s % n) % n) = c t := by
  have hn : 0 < n := by have := hc.four; omega
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [← hc.mod (s + _), ← hc.mod t]
  congr 1
  have : (((s + (t + n - s % n) % n : ℕ)) : ZMod n) = (t : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt s hn; omega),
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rwa [ZMod.natCast_eq_natCast_iff'] at this
section wheelpot
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem pot_mod (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (t : ℕ) :
    ecnt G (yf Y) (rim cl d) 0 t % 2 = ecnt G (yf Y) (rim cl d) 0 (t % cl.length) % 2 := by
  conv_lhs => rw [← Nat.mod_add_div t cl.length]
  induction t / cl.length with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le (t % cl.length + cl.length * k))
      (show t % cl.length + cl.length * k ≤ t % cl.length + cl.length * k + cl.length by omega)
    have h2 := wh_total_even hG hW d (t % cl.length + cl.length * k)
    omega
theorem swp_iff' [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hpos : 0 < cl.length := by have := hW.2.1; omega
  rw [← rim_mod cl d x, ← rim_mod cl d y, wh_swp_iff hG hW d (Nat.mod_lt _ hpos)
    (Nat.mod_lt _ hpos), ← pot_mod hG hW d, ← pot_mod hG hW d]
theorem swp_iff_arc [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hxy : x ≤ y) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) x y % 2 = 0 := by
  rw [swp_iff' hG hW d, ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) hxy]
  omega
end wheelpot
theorem hnext_of {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    {x y : ℕ} (hvx : G.Adj v (c x)) (hvy : G.Adj v (c y)) (hxy : c x ≠ c y)
    (hn : ¬ G.Adj (c x) (c y)) :
    ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r) := by
  intro p hp
  have hn4 := hc.four
  obtain ⟨hx1, hx2⟩ := rot_idx hc p x
  obtain ⟨hy1, hy2⟩ := rot_idx hc p y
  set dx := (x + n - p % n) % n
  set dy := (y + n - p % n) % n
  by_cases h1 : 1 ≤ dx ∧ dx + 2 ≤ n
  · exact ⟨p + dx, by omega, by omega, by rw [hx2]; exact hvx⟩
  by_cases h2 : 1 ≤ dy ∧ dy + 2 ≤ n
  · exact ⟨p + dy, by omega, by omega, by rw [hy2]; exact hvy⟩
  exfalso
  have hne : dx ≠ dy := fun h => hxy (by rw [← hx2, ← hy2, h])
  have hadj := (hc.adj_win p hx1 hy1)
  rw [hx2, hy2] at hadj
  exact hn (hadj.mpr (by omega))
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
def intl (q : ℕ → V) (m : ℕ) : List V := (List.range m).map (fun t => q (t + 1))
theorem range_map_split (q : ℕ → V) (ℓ : ℕ) (h : 1 ≤ ℓ) :
    (List.range (ℓ + 1)).map q = q 0 :: intl q (ℓ - 1) ++ [q ℓ] := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold intl
  rw [List.range_succ, List.map_append, List.range_succ_eq_map]
  simp
theorem mem_intl {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ intl q m ↔ ∃ t, 1 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem intl_length (q : ℕ → V) (m : ℕ) : (intl q m).length = m := by simp [intl]
theorem mem_intl_dropLast {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).dropLast ↔ ∃ t, 1 ≤ t ∧ t + 1 ≤ m ∧ q t = x := by
  unfold intl
  rw [List.dropLast_eq_take, List.length_map, List.length_range, ← List.map_take,
    List.take_range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem mem_intl_tail {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).tail ↔ ∃ t, 2 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  rw [← List.drop_one, ← List.map_drop]
  simp only [List.mem_map, List.mem_drop_iff_getElem, List.length_range, List.getElem_range]
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨1 + i + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, ⟨t - 2, by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]⟩
theorem seg_conn' {G : SimpleGraph V} {wk : ℕ → V} {i j : ℕ}
    (hadj : ∀ t, i ≤ t → t + 1 ≤ j → G.Adj (wk t) (wk (t + 1))) :
    IsConnectedSet G {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z} := by
  have key : ∀ d t (ht : i ≤ t) (htd : t + d ≤ j),
      (G.induce {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z}).Reachable ⟨wk t, t, ht, by omega, rfl⟩
        ⟨wk (t + d), t + d, by omega, htd, rfl⟩ := by
    intro d
    induction d with
    | zero => intro t ht htd; rfl
    | succ d ih =>
      intro t ht htd
      refine (ih t ht (by omega)).trans ?_
      refine SimpleGraph.Adj.reachable ?_
      show G.Adj (wk (t + d)) (wk (t + (d + 1)))
      exact hadj (t + d) (by omega) (by omega)
  rintro u ⟨a, ha1, ha2, rfl⟩ v ⟨b, hb1, hb2, rfl⟩
  rcases le_total a b with hab | hab
  · have := key (b - a) a ha1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this
  · have := key (a - b) b hb1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this.symm
theorem conn_congr {G : SimpleGraph V} {A B : Set V} (h : A = B) (hA : IsConnectedSet G A) :
    IsConnectedSet G B := h ▸ hA
theorem hreach_of_conn {G : SimpleGraph V} {F : Set V} (hF : IsConnectedSet G F) (T : Finset V)
    (hFT : ∀ x ∈ F, x ∈ T) {a b : V} (ha : a ∈ F) (hb : b ∈ F) : (Hgraph G T).Reachable a b := by
  have hr := hF a ha b hb
  let f : G.induce F →g Hgraph G T :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, hFT _ x.2, hFT _ y.2⟩ }
  exact hr.map f
theorem path_through [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Set V}
    (hF : IsConnectedSet G F) {a b fa fb : V} (hfa : fa ∈ F) (hfb : fb ∈ F)
    (ha : G.Adj fa a) (hb : G.Adj fb b) (haF : a ∉ F) (hbF : b ∉ F) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b) :
    ∃ (q : ℕ → V) (ℓ : ℕ), 2 ≤ ℓ ∧ IP G q ℓ ∧ q 0 = a ∧ q ℓ = b ∧
      ∀ t, 1 ≤ t → t + 1 ≤ ℓ → q t ∈ F := by
  classical
  let T : Finset V := insert a (insert b F.toFinset)
  have hFT : ∀ x ∈ F, x ∈ T := fun x hx => by simp [T, hx]
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hr : (Hgraph G T).Reachable a b := by
    have h1 : (Hgraph G T).Adj a fa := ⟨ha.symm, haT, hFT _ hfa⟩
    have h2 : (Hgraph G T).Adj fb b := ⟨hb, hFT _ hfb, hbT⟩
    exact h1.reachable.trans ((hreach_of_conn hF T hFT hfa hfb).trans h2.reachable)
  obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ := exists_induced_path G T haT hbT hr
  have hℓ1 : ℓ ≠ 0 := by rintro rfl; exact hab (h0.symm.trans hℓ)
  have hℓ2 : ℓ ≠ 1 := by
    rintro rfl
    have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [h0, hℓ] at this; exact hnab this
  refine ⟨q, ℓ, by omega, hq, h0, hℓ, fun t ht1 ht2 => ?_⟩
  have := hT t (by omega)
  simp only [T, Finset.mem_insert, Set.mem_toFinset] at this
  rcases this with h | h | h
  · exact absurd (hq.inj t 0 (by omega) (by omega) (h.trans h0.symm)) (by omega)
  · exact absurd (hq.inj t ℓ (by omega) le_rfl (h.trans hℓ.symm)) (by omega)
  · exact h
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem pot_nc [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (h : ¬ IsCompleteTo G (rim cl d x) Y ∨ ¬ IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_zero G (yf Y) (rim cl d) (i := x) (j := x + 1) (fun t h1 h2 hh => by
      have : t = x := by omega
      subst this
      rcases h with h | h
      · exact h (xc_iff.mp hh.1).2
      · exact h (xc_iff.mp hh.2).2), Nat.add_zero]
theorem pot_c [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (hY : ∀ t, rim cl d t ∉ Y)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x + 1 := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_one G (yf Y) (rim cl d) ⟨xc_of (hY x) h0, xc_of (hY (x + 1)) h1⟩]
section wheelfacts
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {cl : List V} {Y : Set V}
theorem rel_pos (hW : IsWheel G cl Y) (d : V) (k : ℕ) {u : V} (hu : u ∈ cl) :
    ∃ s, s < cl.length ∧ rim cl d (k + s) = u := by
  obtain ⟨t, ht, rfl⟩ := (mem_iff_rim d).mp hu
  obtain ⟨h1, h2⟩ := rot_idx (wh_rimHole hW d) k t
  exact ⟨_, h1, h2⟩
theorem rel_inj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) (h : rim cl d (k + s) = rim cl d (k + s')) : s = s' :=
  ((wh_rimHole hW d).shift k).inj_lt hs hs' h
theorem rel_adj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) :
    G.Adj (rim cl d (k + s)) (rim cl d (k + s')) ↔
      (s + 1 = s' ∨ s' + 1 = s ∨ (s + 1 = cl.length ∧ s' = 0) ∨ (s' + 1 = cl.length ∧ s = 0)) :=
  ((wh_rimHole hW d).shift k).adj_lt hs hs'
theorem swp_rel (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := swp_iff' hG hW d x y
theorem swp_refl' (hG : IsBerge G) (hW : IsWheel G cl Y) {u : V} (hu : u ∈ cl) :
    SameWheelParity G cl Y u u := by
  obtain ⟨t, ht, h⟩ := (mem_iff_rim u).mp hu
  have := (swp_rel hG hW u t t).mpr rfl
  rwa [h] at this
theorem edge_complete_of_opp (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h : ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2) :
    IsCompleteTo G (rim cl d x) Y ∧ IsCompleteTo G (rim cl d (x + 1)) Y := by
  by_contra hc
  rw [not_and_or] at hc
  exact h (by rw [pot_nc d x hc])
theorem pot_edge (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2 := by
  have hne := wh_ne_nil hW
  rw [pot_c d x (fun t => hW.2.2.2.2.1 _ (rim_mem hne d t)) h0 h1]
  omega
end wheelfacts
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure Rim [Fintype V] (G : SimpleGraph V) (Y : Set V) (c : ℕ → V) (n : ℕ) (P : ℕ → Bool) :
    Prop where
  F : F6 G
  Yne : Y.Nonempty
  Yc : IsConnectedSet Gᶜ Y
  hc : RimHole G c n
  n6 : 6 ≤ n
  cY : ∀ t, c t ∉ Y
  Pper : ∀ t, P (t + n) = P t
  Pflip : ∀ t, P (t + 1) ≠ P t ↔ (XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)))
  wheel : ∃ i j, XC G (yf Y) (c i) ∧ XC G (yf Y) (c (i + 1)) ∧ XC G (yf Y) (c j) ∧
    XC G (yf Y) (c (j + 1)) ∧ c i ≠ c j ∧ c i ≠ c (j + 1) ∧ c (i + 1) ≠ c j ∧ c (i + 1) ≠ c (j + 1)
structure Std [Fintype V] (G : SimpleGraph V) (Y : Set V) (c : ℕ → V) (n : ℕ) (P : ℕ → Bool)
    (p : ℕ → V) (k m : ℕ) : Prop extends Rim G Y c n P where
  hp : IP G p (k + 1)
  k2 : 2 ≤ k
  p0 : p 0 = c 0
  pm : p (k + 1) = c m
  m2 : 2 ≤ m
  mn : m + 2 ≤ n
  par : P m ≠ P 0
  off : ∀ i t, 1 ≤ i → i ≤ k → p i ≠ c t
  pY : ∀ i, 1 ≤ i → i ≤ k → p i ∉ Y
  pnc : ∀ i, 1 ≤ i → i ≤ k → ¬ IsCompleteTo G (p i) Y
section std
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.B (S : Rim G Y c n P) : IsBerge G := S.F.1.1.1
theorem Rim.ac (S : Rim G Y c n P) : AC G (yf Y) := ac_of_conn S.Yne S.Yc
theorem Rim.cX (S : Rim G Y c n P) (t : ℕ) : c t ∉ yf Y := by rw [mem_yf]; exact S.cY t
theorem Std.pX (S : Std G Y c n P p k m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) : p i ∉ yf Y := by
  rw [mem_yf]; exact S.pY i h1 h2
theorem Std.pnx (S : Std G Y c n P p k m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    ¬ XC G (yf Y) (p i) := fun h => S.pnc i h1 h2 (xc_iff.mp h).2
theorem Rim.npos (S : Rim G Y c n P) : 0 < n := by have := S.n6; omega
theorem Rim.cmod (S : Rim G Y c n P) (t : ℕ) : c (t % n) = c t := S.hc.mod t
theorem Rim.cn (S : Rim G Y c n P) : c n = c 0 := by
  have := S.hc.per 0; simpa using this
theorem Rim.Pmod (S : Rim G Y c n P) (t : ℕ) : P (t % n) = P t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, S.Pper, ih]
theorem Rim.Pn (S : Rim G Y c n P) : P n = P 0 := by
  have := S.Pper 0; simpa using this
theorem Rim.even_n (S : Rim G Y c n P) : Even n := S.hc.ihole.even S.B.1
theorem Rim.flip_c (S : Rim G Y c n P) {t : ℕ} (h : XC G (yf Y) (c t))
    (h' : XC G (yf Y) (c (t + 1))) : P (t + 1) ≠ P t := (S.Pflip t).mpr ⟨h, h'⟩
theorem Rim.flip_n (S : Rim G Y c n P) {t : ℕ}
    (h : ¬ (XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)))) : P (t + 1) = P t := by
  by_contra h'; exact h ((S.Pflip t).mp h')
theorem Rim.opp_c (S : Rim G Y c n P) {t : ℕ} (h : P (t + 1) ≠ P t) :
    XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)) := (S.Pflip t).mp h
theorem Rim.arc_par (S : Rim G Y c n P) (a L : ℕ) :
    P (a + L) = P a ↔ Even (ecnt G (yf Y) c a (a + L)) := by
  induction L with
  | zero => simp [ecnt]
  | succ L ih =>
    rw [show a + (L + 1) = (a + L) + 1 by ring,
      ecnt_split G (yf Y) c (show a ≤ a + L by omega) (show a + L ≤ a + L + 1 by omega)]
    by_cases h : XC G (yf Y) (c (a + L)) ∧ XC G (yf Y) (c (a + L + 1))
    · rw [ecnt_one G (yf Y) c h, Nat.even_add_one, ← ih]
      have := (S.Pflip (a + L)).mpr h
      revert this; cases P (a + L + 1) <;> cases P (a + L) <;> cases P a <;> simp
    · rw [ecnt_zero G (yf Y) c (i := a + L) (j := a + L + 1) (fun t h1 h2 => by
        have : t = a + L := by omega
        subst this; exact h), add_zero, ← ih, S.flip_n h]
theorem Rim.exists_edge (S : Rim G Y c n P) {a b : ℕ} (hab : a ≤ b) (h : P b ≠ P a) :
    ∃ s, a ≤ s ∧ s < b ∧ XC G (yf Y) (c s) ∧ XC G (yf Y) (c (s + 1)) := by
  by_contra hno
  push Not at hno
  apply h
  have := (S.arc_par a (b - a)).mpr (by
    rw [ecnt_zero G (yf Y) c (fun t h1 h2 hh => hno t h1 (by omega) hh.1 hh.2)]; exact ⟨0, rfl⟩)
  rwa [show a + (b - a) = b by omega] at this
theorem Rim.par_const (S : Rim G Y c n P) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → ¬ (XC G (yf Y) (c s) ∧ XC G (yf Y) (c (s + 1)))) : P b = P a := by
  by_contra h'
  obtain ⟨s, h1, h2, h3, h4⟩ := S.exists_edge hab h'
  exact h s h1 h2 ⟨h3, h4⟩
theorem Rim.c_inj (S : Rim G Y c n P) {a b : ℕ} (ha : a < n) (hb : b < n) (h : c a = c b) :
    a = b := S.hc.inj_lt ha hb h
theorem Rim.c_adj (S : Rim G Y c n P) {a b : ℕ} (ha : a < n) (hb : b < n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = n ∧ b = 0) ∨ (b + 1 = n ∧ a = 0)) :=
  S.hc.adj_lt ha hb
theorem Std.p_inj (S : Std G Y c n P p k m) {a b : ℕ} (ha : a ≤ k + 1) (hb : b ≤ k + 1)
    (h : p a = p b) : a = b := S.hp.inj a b ha hb h
theorem Std.p_adj (S : Std G Y c n P p k m) {a b : ℕ} (ha : a ≤ k + 1) (hb : b ≤ k + 1) :
    G.Adj (p a) (p b) ↔ (a + 1 = b ∨ b + 1 = a) := S.hp.adj a b ha hb
theorem Rim.c_idx (S : Rim G Y c n P) (t : ℕ) : ∃ s, s < n ∧ c s = c t ∧ P s = P t :=
  ⟨t % n, Nat.mod_lt _ S.npos, S.cmod t, S.Pmod t⟩
theorem Rim.P_congr (S : Rim G Y c n P) {a b : ℕ} (h : c a = c b) : P a = P b := by
  have := S.hc.inj a b h
  rw [← S.Pmod a, ← S.Pmod b, this]
end std
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ihole_rim {G : SimpleGraph V} {h : ℕ → V} {M : ℕ} (hH : IHole G h M) :
    RimHole G (fun t => h (t % M)) M := by
  have hM : 0 < M := by have := hH.four; omega
  refine ⟨hH.four, fun t => by simp, fun a b hab => hH.inj _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hab,
    fun a b => ?_⟩
  rw [hH.adj _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)]
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  rw [Nat.add_mod a 1, Nat.add_mod b 1]
  rcases Nat.lt_or_ge 1 M with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, succ_mod_eq' ha, succ_mod_eq' hb]
    split_ifs <;> omega
  · have := hH.four; omega
theorem hole_odd_two {G : SimpleGraph V} {X : Finset V} {h : ℕ → V} {M : ℕ} (hB : IsBerge G)
    (hX : AC G X) (hc : RimHole G h M) (hhX : ∀ t, h t ∉ X) (hodd : ecnt G X h 0 M % 2 = 1) :
    ∃ s, s < M ∧ XC G X (h s) ∧ XC G X (h (s + 1)) ∧
      ∀ t, t < M → XC G X (h t) → t = s ∨ t = s + 1 ∨ (s + 1 = M ∧ t = 0) := by
  obtain ⟨s, -, hsM, h1, h2⟩ := ecnt_pos G X h hodd
  refine ⟨s, hsM, h1, h2, fun t ht htX => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hts, hts1, hts2⟩ := hne
  have hM4 := hc.four
  have hevM : Even M := hc.ihole.even hB.1
  obtain ⟨e1, e2⟩ := rot_idx hc (s + 1) t
  set e := (t + M - (s + 1) % M) % M with he
  have hcE : h (s + 1 + e) = h t := e2
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    rw [this, Nat.add_zero] at hcE
    have := hc.inj _ _ hcE
    rw [Nat.mod_eq_of_lt ht] at this
    rcases Nat.lt_or_ge (s + 1) M with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at this; exact hts1 this.symm
    · have hM' : s + 1 = M := by omega
      rw [hM', Nat.mod_self] at this; exact hts2 hM' this.symm
  have he2 : e + 2 ≤ M := by
    by_contra h0
    have : e = M - 1 := by omega
    rw [this, show s + 1 + (M - 1) = s + M by omega, hc.per] at hcE
    have := hc.inj _ _ hcE
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hsM] at this
    exact hts this.symm
  have hXe : XC G X (h (s + 1 + e)) := hcE ▸ htX
  have q1 := h23 hB hX hc hhX e (s + 1) he2 h2 hXe
    ⟨M - 1, by omega, by omega, by rw [show s + 1 + (M - 1) = s + M by omega, hc.per]; exact h1⟩
  have q2 := h23 hB hX hc hhX (M - 1 - e) (s + 1 + e) (by omega) hXe
    (by rw [show s + 1 + e + (M - 1 - e) = s + M by omega, hc.per]; exact h1)
    ⟨M - e, by omega, by omega,
      by rw [show s + 1 + e + (M - e) = (s + 1) + M by omega, hc.per]; exact h2⟩
  have q3 := ecnt_one G X h ⟨h1, h2⟩
  have tot := ecnt_full (G := G) (X := X) hc.per s
  rw [ecnt_split G X h (show s ≤ s + 1 by omega) (show s + 1 ≤ s + M by omega),
    ecnt_split G X h (show s + 1 ≤ s + 1 + e by omega) (show s + 1 + e ≤ s + M by omega)] at tot
  rw [show s + 1 + e + (M - 1 - e) = s + M by omega] at q2
  obtain ⟨r, hr⟩ := hevM
  omega
section arc
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.arc_hole (S : Rim G Y c n P) {a L r : ℕ} {q : ℕ → V} (hq : IP G q r)
    (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n) (h4 : 2 ≤ L + r)
    (qoff : ∀ t s, t ≤ r → q t ≠ c s)
    (qX : ∀ t, t ≤ r → q t ∉ yf Y)
    (qnx : ∀ t, t ≤ r → ¬ XC G (yf Y) (q t))
    (qadj : ∀ t s, t ≤ r → s ≤ L →
      (G.Adj (q t) (c (a + s)) ↔ ((t = 0 ∧ s = 0) ∨ (t = r ∧ s = L)))) :
    Even (L + r) ∧ (P (a + L) ≠ P a → ∃ s, s < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = s ∨ s' = s + 1))) := by
  have h1 : IP G (fun t => c (a + t)) L := (S.hc.shift a).ip hLn
  have h2 : IP G (fun t => q (r - t)) r := hq.rev
  have hd : ∀ i j, i ≤ L → j ≤ r → c (a + i) ≠ q (r - j) := fun i j hi hj h =>
    qoff (r - j) (a + i) (by omega) h.symm
  have hcc : ∀ i j, i ≤ L → j ≤ r → (G.Adj (c (a + i)) (q (r - j)) ↔
      ((i = L ∧ j = 0) ∨ (i = 0 ∧ j = r))) := by
    intro i j hi hj
    rw [G.adj_comm, qadj (r - j) i (by omega) hi]
    omega
  have hH := hole_of_append h1 h2 hd hcc (by omega)
  have hevn : Even (L + r) := by
    have := hH.even S.B.1
    rw [show L + r + 2 = (L + r) + 2 by ring, Nat.even_add] at this
    exact this.mpr (by decide)
  refine ⟨hevn, fun hP => ?_⟩
  set M := L + r + 2 with hMdef
  set H := app (fun t => c (a + t)) L (fun t => q (r - t)) with hHdef
  have hR := ihole_rim hH
  have hHX : ∀ t, H (t % M) ∉ yf Y := by
    intro t
    by_cases ht : t % M ≤ L
    · rw [hHdef, app_le ht]; exact S.cX _
    · rw [hHdef, app_gt (by omega)]
      exact qX _ (by omega)
  have hval : ∀ t, t ≤ L → H (t % M) = c (a + t) := fun t ht => by
    rw [Nat.mod_eq_of_lt (by omega), hHdef, app_le ht]
  have hnx : ∀ t, L < t → t < M → ¬ XC G (yf Y) (H (t % M)) := fun t h1 h2 => by
    rw [Nat.mod_eq_of_lt h2, hHdef, app_gt h1]; exact qnx _ (by omega)
  have e1 : ecnt G (yf Y) (fun t => H (t % M)) 0 M = ecnt G (yf Y) c a (a + L) := by
    rw [ecnt_split G (yf Y) _ (Nat.zero_le L) (show L ≤ M by omega)]
    have z : ecnt G (yf Y) (fun t => H (t % M)) L M = 0 := by
      apply ecnt_zero
      intro t ht1 ht2 hh
      by_cases hte : t + 1 = M
      · exact hnx t (by omega) ht2 hh.1
      · exact hnx (t + 1) (by omega) (by omega) hh.2
    rw [z, Nat.add_zero, show ecnt G (yf Y) c a (a + L) = ecnt G (yf Y) (fun t => c (a + t)) 0 L by
      rw [ecnt_shift]; simp]
    exact ecnt_congr (fun r _ hr => hval r hr)
  have hodd : ecnt G (yf Y) (fun t => H (t % M)) 0 M % 2 = 1 := by
    rw [e1]
    have := (S.arc_par a L).not.mp hP
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at this; exact this
  obtain ⟨s, hs, hs1, hs2, hall⟩ := hole_odd_two S.B S.ac hR hHX hodd
  have hsL : s < L := by
    by_contra hge
    by_cases hsl : s = L
    · subst hsl; exact hnx (s + 1) (by omega) (by omega) hs2
    · exact hnx s (by omega) hs hs1
  refine ⟨s, hsL, fun s' hs' => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [← hval s' hs'] at hx
    rcases hall s' (by omega) (by simpa using hx) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rcases hx with rfl | rfl
    · rw [← hval s' hs']; exact hs1
    · rw [← hval (s + 1) hs']; exact hs2
end arc
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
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
section paths
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.path_even (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) {v : V} (hv : XC G (yf Y) v)
    (hvn : ∀ t, 0 < t → t < ℓ → ¬ G.Adj v (q t)) : Even ℓ := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨t, h1, h2, h3⟩ := corollary_2_1 S.B S.ac hq hodd hqX h0 hl (by
    rintro ⟨i, hi, hi1, hi2⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hint 1 (by omega) (by omega) hi2
    · exact hint i (by omega) hi hi1) hv
  exact hvn t h1 h2 h3
theorem Rim.path_adj (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hodd : Odd ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) {v : V} (hv : XC G (yf Y) v) :
    ∃ t, 0 < t ∧ t < ℓ ∧ G.Adj v (q t) := by
  by_contra hno
  push Not at hno
  exact (Nat.not_even_iff_odd.mpr hodd) (S.path_even hq hℓ hqX h0 hl hint hv hno)
theorem Rim.len3 (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hodd : Odd ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) : ℓ = 3 := by
  by_contra h3
  have h5 : 5 ≤ ℓ := by obtain ⟨r, hr⟩ := hodd; omega
  apply SPGT.S14.crst_13_6_long G S.F.1 Y S.Yc ((List.range (ℓ + 1)).map q)
    (isInducedPath_of_IP hq) (by simpa using hodd) (by simp; omega)
  · intro v hv
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < ℓ + 1 ∧ q t = v := by simpa using hv
    have := hqX t (by omega); rw [mem_yf] at this; exact this
  · intro v hv
    rcases hv with hv | hv
    · rw [List.head?_eq_getElem?] at hv
      obtain ⟨-, hv⟩ := getElem?_range_map q (ℓ + 1) 0 v hv
      rw [← hv]; exact (xc_iff.mp h0).2
    · rw [List.getLast?_eq_getElem?] at hv
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel] at hv
      obtain ⟨-, hv⟩ := getElem?_range_map q (ℓ + 1) ℓ v hv
      rw [← hv]; exact (xc_iff.mp hl).2
  · intro i u w hu hw ⟨hcu, hcw⟩
    obtain ⟨hi1, rfl⟩ := getElem?_range_map q (ℓ + 1) i u hu
    obtain ⟨hi2, rfl⟩ := getElem?_range_map q (ℓ + 1) (i + 1) w hw
    by_cases hi0 : i = 0
    · subst hi0
      exact hint 1 (by omega) (by omega) (xc_of (by have := hqX 1 (by omega); rwa [mem_yf] at this) hcw)
    · exact hint i (by omega) (by omega) (xc_of (by have := hqX i (by omega); rwa [mem_yf] at this) hcu)
end paths
theorem long_prism3 {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) (q : Fin 3 → ℕ → V)
    (l : Fin 3 → ℕ) (hq : ∀ i, IP G (q i) (l i)) (hl : ∀ i, 1 ≤ l i)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ l i → t ≤ l j → q i s ≠ q j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ l i → t ≤ l j →
      (G.Adj (q i s) (q j t) ↔ ((s = 0 ∧ t = 0) ∨ (s = l i ∧ t = l j))))
    (hlong : ∃ i, 2 ≤ l i) : False := by
  apply hLP
  refine ⟨fun i => (List.range (l i + 1)).map (q i), ⟨⟨fun i => ⟨isInducedPath_of_IP (hq i),
    by simp; have := hl i; omega⟩, ?_, ?_⟩, ?_⟩⟩
  · intro i j hij x hx hy
    obtain ⟨s, hs, rfl⟩ : ∃ s, s < l i + 1 ∧ q i s = x := by simpa using hx
    obtain ⟨t, ht, he⟩ : ∃ t, t < l j + 1 ∧ q j t = q i s := by simpa using hy
    exact hdisj i j hij s t (by omega) (by omega) he.symm
  · intro i j hij x hx y hy
    obtain ⟨s, hs, rfl⟩ : ∃ s, s < l i + 1 ∧ q i s = x := by simpa using hx
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < l j + 1 ∧ q j t = y := by simpa using hy
    rw [hedge i j hij s t (by omega) (by omega)]
    simp only [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.length_map,
      List.length_range, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_range (show 0 < l i + 1 by omega), List.getElem?_range (show 0 < l j + 1 by omega),
      List.getElem?_range (show l i < l i + 1 by omega), List.getElem?_range (show l j < l j + 1 by omega),
      Option.map_some, Option.some.injEq]
    have i1 : q i 0 = q i s ↔ s = 0 :=
      ⟨fun h => ((hq i).inj 0 s (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i2 : q j 0 = q j t ↔ t = 0 :=
      ⟨fun h => ((hq j).inj 0 t (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i3 : q i (l i) = q i s ↔ s = l i :=
      ⟨fun h => ((hq i).inj _ s (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i4 : q j (l j) = q j t ↔ t = l j :=
      ⟨fun h => ((hq j).inj _ t (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    rw [i1, i2, i3, i4]
  · obtain ⟨i, hi⟩ := hlong
    exact ⟨i, by simp; omega⟩
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure S153 (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (n ch i cj : ℕ) (f : ℕ → V)
    (L : ℕ) : Prop where
  h0 : 0 < ch
  hi : ch < i
  ij : i + 1 < cj
  jn : cj + 1 < n
  inj : ∀ a b, a < n → b < n → c a = c b → a = b
  adj : ∀ a b, a < n → b < n → ¬ (a = ch ∧ b = cj) → ¬ (a = cj ∧ b = ch) →
    (G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n)))
  cX : ∀ a, a < n → c a ∉ X
  xc : ∀ a, a < n → (XC G X (c a) ↔ (a + 1 = n ∨ a = 0 ∨ a = i ∨ a = i + 1))
  fip : IP G f L
  f0 : f 0 = c ch
  fL : f L = c cj
  fX : ∀ t, t ≤ L → f t ∉ X
  fxc : ∀ t, t ≤ L → ¬ XC G X (f t)
  fd : ∀ t a, 0 < t → t < L → a < n → f t ≠ c a
  fn : ∀ t a, 0 < t → t < L → a < n → a ≠ ch → a ≠ cj → ¬ G.Adj (f t) (c a)
theorem S153.false [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V}
    {n ch i cj : ℕ} {f : ℕ → V} {L : ℕ} (S : S153 G (yf Y) c n ch i cj f L) (hF : F6 G)
    (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) : False := by
  have hn : 0 < n := by have := S.jn; omega
  have hY : ∀ a, a < n → c a ∉ Y := fun a ha => by have := S.cX a ha; rwa [mem_yf] at this
  have hL : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    subst this
    have := S.inj ch cj (by have := S.jn; have := S.ij; have := S.hi; omega) (by have := S.jn; omega)
      (by rw [← S.f0, ← S.fL])
    have := S.hi; have := S.ij; omega
  obtain ⟨x, hx, hxc⟩ := SPGT.S16.crst_15_3 G hF ((List.range n).map c)
    (by simp; have := S.jn; have := S.ij; have := S.hi; have := S.h0; omega)
    (List.Nodup.map_on (fun a ha b hb hab => S.inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) hab)
      List.nodup_range) ch i cj S.h0 S.hi S.ij (by simpa using S.jn)
    (by
      intro a b u w hu hw h1 h2
      obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
      obtain ⟨hb, rfl⟩ := getElem?_range_map c n b w hw
      simp only [List.length_map, List.length_range]
      rw [S.adj a b ha hb h1 h2, succ_mod_eq' ha, succ_mod_eq' hb]
      split_ifs <;> omega)
    Y hYne hYc
    (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ : ∃ a, a < n ∧ c a = v := by simpa using hv
      exact hY a ha)
    (by
      intro a u hu
      obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
      simp only [List.length_map, List.length_range]
      rw [← S.xc a ha, xc_iff]
      exact ⟨fun h => ⟨hY a ha, h⟩, fun h => h.2⟩)
    ((List.range (L + 1)).map f) (c ch) (c cj)
    (getElem?_range_map_of_lt c n ch (by have := S.jn; have := S.ij; have := S.hi; omega))
    (getElem?_range_map_of_lt c n cj (by have := S.jn; omega))
    (isInducedPath_of_IP S.fip)
    (by rw [List.head?_eq_getElem?, getElem?_range_map_of_lt f (L + 1) 0 (by omega), S.f0])
    (by rw [List.getLast?_eq_getElem?]; simp [S.fL])
    (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
      have := S.fX t (by omega); rwa [mem_yf] at this)
    (by
      intro x hx hx1 hx2
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
      have ht0 : 0 < t := by
        by_contra h0; have : t = 0 := by omega
        subst this; exact hx1 S.f0
      have htL : t < L := by
        by_contra h0; have : t = L := by omega
        subst this; exact hx2 S.fL
      refine ⟨fun hmem => ?_, fun a u hu ha1 ha2 => ?_⟩
      · obtain ⟨a, ha, he⟩ : ∃ a, a < n ∧ c a = f t := by simpa using hmem
        exact S.fd t a ht0 htL ha he.symm
      · obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
        exact S.fn t a ht0 htL ha ha1 ha2)
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
  exact S.fxc t (by omega) (xc_iff.mpr ⟨by have := S.fX t (by omega); rwa [mem_yf] at this, hxc⟩)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem RimHole.eq_of_mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {a b : ℕ}
    (hab : a % n = b % n) : c a = c b := by rw [← h.mod a, ← h.mod b, hab]
theorem RimHole.succ_congr {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {a b : ℕ}
    (hab : c a = c b) : c (a + 1) = c (b + 1) := by
  apply h.eq_of_mod
  rw [Nat.add_mod, h.inj a b hab, ← Nat.add_mod]
theorem refl_mod_succ {n t : ℕ} (hn : 0 < n) :
    (n - t % n) % n = (n - (t + 1) % n + 1) % n := by
  have ht := Nat.mod_lt t hn
  rw [Nat.add_mod t 1]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, succ_mod_eq' ht]
    split_ifs with h
    · rw [show n - t % n = 1 by omega, Nat.sub_zero, Nat.add_mod_left]
    · rw [show n - (t % n + 1) + 1 = n - t % n by omega]
  · have : n = 1 := by omega
    subst this; simp
section rimops
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.shift (S : Rim G Y c n P) (s : ℕ) :
    Rim G Y (fun t => c (s + t)) n (fun t => P (s + t)) := by
  refine ⟨S.F, S.Yne, S.Yc, S.hc.shift s, S.n6, fun t => S.cY _, fun t => by
    rw [← Nat.add_assoc, S.Pper], fun t => by
    rw [← Nat.add_assoc]; exact S.Pflip (s + t), ?_⟩
  obtain ⟨i, j, h1, h2, h3, h4, d1, d2, d3, d4⟩ := S.wheel
  obtain ⟨-, ei⟩ := rot_idx S.hc s i
  obtain ⟨-, ej⟩ := rot_idx S.hc s j
  have ei1 := S.hc.succ_congr ei
  have ej1 := S.hc.succ_congr ej
  rw [Nat.add_assoc] at ei1 ej1
  refine ⟨(i + n - s % n) % n, (j + n - s % n) % n, ?_⟩
  rw [ei, ej, ei1, ej1]
  exact ⟨h1, h2, h3, h4, d1, d2, d3, d4⟩
theorem Rim.refl (S : Rim G Y c n P) :
    Rim G Y (fun t => c (n - t % n)) n (fun t => P (n - t % n)) := by
  have hn := S.npos
  have hc' : RimHole G (fun t => c (n - t % n)) n := by
    have := S.hc.refl 0; simpa using this
  have key : ∀ t, c (n - t % n) = c (n - (t + 1) % n + 1) ∧ P (n - t % n) = P (n - (t + 1) % n + 1) :=
    fun t => ⟨S.hc.eq_of_mod (refl_mod_succ hn), by
      rw [← S.Pmod (n - t % n), ← S.Pmod (n - (t + 1) % n + 1), refl_mod_succ hn]⟩
  refine ⟨S.F, S.Yne, S.Yc, hc', S.n6, fun t => S.cY _, fun t => by
    simp only [Nat.add_mod_right], fun t => ?_, ?_⟩
  · show (P (n - (t + 1) % n) ≠ P (n - t % n)) ↔ (XC G (yf Y) (c (n - t % n)) ∧ XC G (yf Y) (c (n - (t + 1) % n)))
    rw [(key t).1, (key t).2]
    rw [ne_comm, S.Pflip]
    tauto
  · obtain ⟨i, j, h1, h2, h3, h4, d1, d2, d3, d4⟩ := S.wheel
    have pos : ∀ t, c (n - (n - 1 - t % n) % n) = c (t + 1) ∧
        c (n - (n - 1 - t % n + 1) % n) = c t := by
      intro t
      have ht := Nat.mod_lt t hn
      constructor
      · rw [Nat.mod_eq_of_lt (by omega), show n - (n - 1 - t % n) = t % n + 1 by omega]
        apply S.hc.eq_of_mod; rw [Nat.add_mod t 1, Nat.add_mod (t % n) 1, Nat.mod_mod]
      · rw [show n - 1 - t % n + 1 = n - t % n by omega]
        apply S.hc.eq_of_mod
        by_cases h0 : t % n = 0
        · rw [h0]; simp
        · rw [Nat.mod_eq_of_lt (show n - t % n < n by omega), show n - (n - t % n) = t % n by omega,
            Nat.mod_mod]
    refine ⟨n - 1 - i % n, n - 1 - j % n, ?_⟩
    rw [(pos i).1, (pos i).2, (pos j).1, (pos j).2]
    exact ⟨h2, h1, h4, h3, d4, d3, d2, d1⟩
theorem Std.refl (S : Std G Y c n P p k m) :
    Std G Y (fun t => c (n - t % n)) n (fun t => P (n - t % n)) p k (n - m) := by
  have hn := S.npos
  have hm := S.m2
  have hmn := S.mn
  refine ⟨S.toRim.refl, S.hp, S.k2, ?_, ?_, by omega, by omega, ?_, fun i t h1 h2 => S.off i _ h1 h2,
    S.pY, S.pnc⟩
  · simp only [Nat.zero_mod, Nat.sub_zero]; rw [S.cn]; exact S.p0
  · show p (k + 1) = c (n - (n - m) % n)
    rw [Nat.mod_eq_of_lt (by omega), show n - (n - m) = m by omega]; exact S.pm
  · show P (n - (n - m) % n) ≠ P (n - 0 % n)
    rw [Nat.mod_eq_of_lt (by omega), show n - (n - m) = m by omega, Nat.zero_mod,
      Nat.sub_zero, S.Pn]; exact S.par
theorem Std.rev (S : Std G Y c n P p k m) :
    Std G Y (fun t => c (m + t)) n (fun t => P (m + t)) (fun t => p (k + 1 - t)) k (n - m) := by
  have hm := S.m2
  have hmn := S.mn
  refine ⟨S.toRim.shift m, S.hp.rev, S.k2, ?_, ?_, by omega, by omega, ?_,
    fun i t h1 h2 => S.off _ _ (by omega) (by omega), fun i h1 h2 => S.pY _ (by omega) (by omega),
    fun i h1 h2 => S.pnc _ (by omega) (by omega)⟩
  · simp only [Nat.sub_zero, Nat.add_zero]; exact S.pm
  · simp only [Nat.sub_self]; rw [show m + (n - m) = n by omega, S.cn]; exact S.p0
  · simp only [Nat.add_zero]; rw [show m + (n - m) = n by omega, S.Pn]; exact S.par.symm
end rimops
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ip_congr {H : SimpleGraph V} {p q : ℕ → V} {k : ℕ} (hp : IP H p k)
    (h : ∀ t, t ≤ k → p t = q t) : IP H q k :=
  ⟨fun a b ha hb hab => hp.inj a b ha hb (by rw [h a ha, h b hb]; exact hab),
   fun a b ha hb => by rw [← h a ha, ← h b hb]; exact hp.adj a b ha hb⟩
theorem ip_app {H : SimpleGraph V} {p q : ℕ → V} {k l : ℕ} (h1 : IP H p k) (h2 : IP H q l)
    (hd : ∀ i j, i ≤ k → j ≤ l → p i ≠ q j)
    (hc : ∀ i j, i ≤ k → j ≤ l → H.Adj (p i) (q j) → (i = k ∧ j = 0))
    (hj : H.Adj (p k) (q 0)) : IP H (app p k q) (k + l + 1) :=
  IP.append h1 h2 hd (fun i j hi hj' => ⟨hc i j hi hj', fun ⟨e1, e2⟩ => by rw [e1, e2]; exact hj⟩)
section rimw
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.norm_w (S : Rim G Y c n P) (s : ℕ) {a : ℕ} (h1 : s ≤ a) (h2 : a ≤ s + n) :
    c a = c (s + (if a = s + n then 0 else a - s)) := by
  split_ifs with h
  · rw [h, Nat.add_zero, S.hc.per]
  · congr 1; omega
theorem Rim.adj_w (S : Rim G Y c n P) (s : ℕ) {a b : ℕ} (ha1 : s ≤ a) (ha2 : a ≤ s + n)
    (hb1 : s ≤ b) (hb2 : b ≤ s + n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = s ∧ b + 1 = s + n) ∨
      (b = s ∧ a + 1 = s + n) ∨ (a = s + n ∧ b = s + 1) ∨ (b = s + n ∧ a = s + 1)) := by
  have hn := S.n6
  have hx : (if a = s + n then 0 else a - s) < n := by split_ifs <;> omega
  have hy : (if b = s + n then 0 else b - s) < n := by split_ifs <;> omega
  rw [S.norm_w s ha1 ha2, S.norm_w s hb1 hb2, S.hc.adj_win s hx hy]
  split_ifs at hx hy ⊢ <;> constructor <;> intro h <;> (try simp only [false_or, or_false] at h) <;> omega
theorem Rim.eq_w (S : Rim G Y c n P) (s : ℕ) {a b : ℕ} (ha1 : s ≤ a) (ha2 : a ≤ s + n)
    (hb1 : s ≤ b) (hb2 : b ≤ s + n) :
    c a = c b ↔ (a = b ∨ (a = s ∧ b = s + n) ∨ (a = s + n ∧ b = s)) := by
  have hn := S.n6
  constructor
  · intro h
    rw [S.norm_w s ha1 ha2, S.norm_w s hb1 hb2] at h
    have := S.hc.inj_win s (by split_ifs <;> omega) (by split_ifs <;> omega) h
    revert this; split_ifs <;> omega
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [S.hc.per]
    · rw [S.hc.per]
theorem Rim.fwd (S : Rim G Y c n P) (a L : ℕ) (hL : L + 2 ≤ n) : IP G (fun t => c (a + t)) L :=
  (S.hc.shift a).ip hL
theorem Rim.bwd (S : Rim G Y c n P) {b L : ℕ} (hLb : L ≤ b) (hL : L + 2 ≤ n) :
    IP G (fun t => c (b - t)) L :=
  ip_congr ((S.fwd (b - L) L hL).rev) (fun t ht => by congr 1; omega)
theorem Rim.wheel_par (S : Rim G Y c n P) (e : ℕ) :
    ∃ t, t < n ∧ XC G (yf Y) (c t) ∧ c t ≠ c e ∧ P t = P e := by
  obtain ⟨i, j, h1, h2, h3, h4, d1, d2, d3, d4⟩ := S.wheel
  have key : ∀ x, XC G (yf Y) (c x) → XC G (yf Y) (c (x + 1)) → c x ≠ c e → c (x + 1) ≠ c e →
      ∃ t, t < n ∧ XC G (yf Y) (c t) ∧ c t ≠ c e ∧ P t = P e := by
    intro x hx hx1 ne1 ne2
    have hf := S.flip_c hx hx1
    by_cases hpx : P x = P e
    · exact ⟨x % n, Nat.mod_lt _ S.npos, by rw [S.cmod]; exact hx, by rw [S.cmod]; exact ne1,
        by rw [S.Pmod]; exact hpx⟩
    · have hq : P (x + 1) = P e := by
        revert hf hpx; cases P (x + 1) <;> cases P x <;> cases P e <;> simp
      exact ⟨(x + 1) % n, Nat.mod_lt _ S.npos, by rw [S.cmod]; exact hx1,
        by rw [S.cmod]; exact ne2, by rw [S.Pmod]; exact hq⟩
  by_cases hi : c i ≠ c e ∧ c (i + 1) ≠ c e
  · exact key i h1 h2 hi.1 hi.2
  · refine key j h3 h4 ?_ ?_
    · intro hj; apply hi; constructor
      · intro h; exact d1 (h.trans hj.symm)
      · intro h; exact d3 (h.trans hj.symm)
    · intro hj; apply hi; constructor
      · intro h; exact d2 (h.trans hj.symm)
      · intro h; exact d4 (h.trans hj.symm)
end rimw
theorem long_prism_abd {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) (a b d : ℕ → V)
    (la lb ld : ℕ) (ha : IP G a la) (hb : IP G b lb) (hd : IP G d ld) (h1a : 1 ≤ la)
    (h1b : 1 ≤ lb) (h1d : 1 ≤ ld) (hlong : 2 ≤ la ∨ 2 ≤ lb ∨ 2 ≤ ld)
    (hab : ∀ s t, s ≤ la → t ≤ lb → a s ≠ b t ∧
      (G.Adj (a s) (b t) ↔ ((s = 0 ∧ t = 0) ∨ (s = la ∧ t = lb))))
    (had : ∀ s t, s ≤ la → t ≤ ld → a s ≠ d t ∧
      (G.Adj (a s) (d t) ↔ ((s = 0 ∧ t = 0) ∨ (s = la ∧ t = ld))))
    (hbd : ∀ s t, s ≤ lb → t ≤ ld → b s ≠ d t ∧
      (G.Adj (b s) (d t) ↔ ((s = 0 ∧ t = 0) ∨ (s = lb ∧ t = ld)))) : False := by
  have sym : ∀ (x y : ℕ → V) (lx ly : ℕ), (∀ s t, s ≤ lx → t ≤ ly → x s ≠ y t ∧
      (G.Adj (x s) (y t) ↔ ((s = 0 ∧ t = 0) ∨ (s = lx ∧ t = ly)))) →
      ∀ s t, s ≤ ly → t ≤ lx → y s ≠ x t ∧
      (G.Adj (y s) (x t) ↔ ((s = 0 ∧ t = 0) ∨ (s = ly ∧ t = lx))) := by
    intro x y lx ly h s t hs ht
    obtain ⟨h1, h2⟩ := h t s ht hs
    refine ⟨fun e => h1 e.symm, ?_⟩
    rw [G.adj_comm, h2]; tauto
  apply long_prism3 hLP ![a, b, d] ![la, lb, ld]
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · exact (hab s t hs ht).1
    · exact (had s t hs ht).1
    · exact (sym _ _ _ _ hab s t hs ht).1
    · exact (hbd s t hs ht).1
    · exact (sym _ _ _ _ had s t hs ht).1
    · exact (sym _ _ _ _ hbd s t hs ht).1
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · exact (hab s t hs ht).2
    · exact (had s t hs ht).2
    · exact (sym _ _ _ _ hab s t hs ht).2
    · exact (hbd s t hs ht).2
    · exact (sym _ _ _ _ had s t hs ht).2
    · exact (sym _ _ _ _ hbd s t hs ht).2
  · rcases hlong with h | h | h
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa⟩
    · exact ⟨2, by simpa⟩
theorem link_abd {G : SimpleGraph V} (hB : IsBerge G) (v : V) (a b d : ℕ → V) (la lb ld : ℕ)
    (ha : IP G a la) (hb : IP G b lb) (hd : IP G d ld)
    (hva : ∀ t, t ≤ la → v ≠ a t) (hvb : ∀ t, t ≤ lb → v ≠ b t) (hvd : ∀ t, t ≤ ld → v ≠ d t)
    (hab : ∀ s t, s ≤ la → t ≤ lb → a s ≠ b t ∧ (G.Adj (a s) (b t) ↔ (s = 0 ∧ t = 0)))
    (had : ∀ s t, s ≤ la → t ≤ ld → a s ≠ d t ∧ (G.Adj (a s) (d t) ↔ (s = 0 ∧ t = 0)))
    (hbd : ∀ s t, s ≤ lb → t ≤ ld → b s ≠ d t ∧ (G.Adj (b s) (d t) ↔ (s = 0 ∧ t = 0)))
    (na : ∃ t, t ≤ la ∧ G.Adj v (a t)) (nb : ∃ t, t ≤ lb ∧ G.Adj v (b t))
    (nd : ∃ t, t ≤ ld ∧ G.Adj v (d t)) :
    (G.Adj v (a 0) ∧ G.Adj v (b 0)) ∨ (G.Adj v (a 0) ∧ G.Adj v (d 0)) ∨
      (G.Adj v (b 0) ∧ G.Adj v (d 0)) := by
  have sym : ∀ (x y : ℕ → V) (lx ly : ℕ), (∀ s t, s ≤ lx → t ≤ ly → x s ≠ y t ∧
      (G.Adj (x s) (y t) ↔ (s = 0 ∧ t = 0))) →
      ∀ s t, s ≤ ly → t ≤ lx → y s ≠ x t ∧ (G.Adj (y s) (x t) ↔ (s = 0 ∧ t = 0)) := by
    intro x y lx ly h s t hs ht
    obtain ⟨h1, h2⟩ := h t s ht hs
    refine ⟨fun e => h1 e.symm, ?_⟩
    rw [G.adj_comm, h2]; tauto
  obtain ⟨i, j, hij, hi, hj⟩ := link_triangle hB v ![a, b, d] ![la, lb, ld]
    (fun i => by fin_cases i <;> simpa)
    (fun i t ht => by fin_cases i <;> simp at ht ⊢ <;> solve_by_elim)
    (by
      intro i j hij s t hs ht
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
      · exact (hab s t hs ht).1
      · exact (had s t hs ht).1
      · exact (sym _ _ _ _ hab s t hs ht).1
      · exact (hbd s t hs ht).1
      · exact (sym _ _ _ _ had s t hs ht).1
      · exact (sym _ _ _ _ hbd s t hs ht).1)
    (by
      intro i j hij s t hs ht
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
      · exact (hab s t hs ht).2
      · exact (had s t hs ht).2
      · exact (sym _ _ _ _ hab s t hs ht).2
      · exact (hbd s t hs ht).2
      · exact (sym _ _ _ _ had s t hs ht).2
      · exact (sym _ _ _ _ hbd s t hs ht).2)
    (fun i => by fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section w6
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.eq0 (S : Rim G Y c n P) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    c a = c b ↔ (a = b ∨ (a = 0 ∧ b = n) ∨ (a = n ∧ b = 0)) := by
  have := S.eq_w 0 (Nat.zero_le a) (by omega) (Nat.zero_le b) (by omega)
  simpa using this
theorem Rim.adj0 (S : Rim G Y c n P) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨
      (b = 0 ∧ a + 1 = n) ∨ (a = n ∧ b = 1) ∨ (b = n ∧ a = 1)) := by
  have := S.adj_w 0 (Nat.zero_le a) (by omega) (Nat.zero_le b) (by omega)
  simpa using this
theorem Rim.no_tri (S : Rim G Y c n P) {x y z : ℕ} (h1 : G.Adj (c x) (c y))
    (h2 : G.Adj (c y) (c z)) (h3 : G.Adj (c x) (c z)) : False := by
  rw [← S.cmod x, ← S.cmod y] at h1
  rw [← S.cmod y, ← S.cmod z] at h2
  rw [← S.cmod x, ← S.cmod z] at h3
  have hx := Nat.mod_lt x S.npos
  have hy := Nat.mod_lt y S.npos
  have hz := Nat.mod_lt z S.npos
  rw [S.c_adj hx hy] at h1
  rw [S.c_adj hy hz] at h2
  rw [S.c_adj hx hz] at h3
  have := S.n6
  omega
theorem Std.prism01 (S : Std G Y c n P p k m) {a : ℕ} (ha : 2 ≤ a) (ha' : a + 2 ≤ n)
    (h11 : G.Adj (p 1) (c 1)) (hka : G.Adj (p k) (c a)) (hka1 : G.Adj (p k) (c (a + 1)))
    (n1 : ∀ t, G.Adj (p 1) (c t) → c t = c 0 ∨ c t = c 1)
    (ni : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t))
    (nk : ∀ t, G.Adj (p k) (c t) → c t = c a ∨ c t = c (a + 1)) : False := by
  have hk := S.k2
  have hn := S.n6
  have h10 : G.Adj (p 1) (c 0) := by
    rw [← S.p0]; exact (S.p_adj (by omega) (by omega)).mpr (Or.inr rfl)
  refine long_prism_abd S.F.1.2.1 (fun t => p (1 + t)) (fun t => c (1 + t)) (fun t => c (n - t))
    (k - 1) (a - 1) (n - a - 1) (S.hp.sub 1 k (by omega) (by omega)) (S.fwd 1 (a - 1) (by omega))
    (S.bwd (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · intro s t hs ht
    refine ⟨S.off _ _ (by omega) (by omega), ⟨fun hadj => ?_, ?_⟩⟩
    · by_cases hs0 : s = 0
      · subst hs0
        rcases n1 _ hadj with h | h
        · rw [S.eq0 (by omega) (by omega)] at h; omega
        · rw [S.eq0 (by omega) (by omega)] at h; omega
      · by_cases hsk : 1 + s = k
        · rw [hsk] at hadj
          rcases nk _ hadj with h | h
          · rw [S.eq0 (by omega) (by omega)] at h; omega
          · rw [S.eq0 (by omega) (by omega)] at h; omega
        · exact absurd hadj (ni _ _ (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h11
      · rw [show 1 + (k - 1) = k by omega, show 1 + (a - 1) = a by omega]; exact hka
  · intro s t hs ht
    refine ⟨S.off _ _ (by omega) (by omega), ⟨fun hadj => ?_, ?_⟩⟩
    · by_cases hs0 : s = 0
      · subst hs0
        rcases n1 _ hadj with h | h
        · rw [S.eq0 (by omega) (by omega)] at h; omega
        · rw [S.eq0 (by omega) (by omega)] at h; omega
      · by_cases hsk : 1 + s = k
        · rw [hsk] at hadj
          rcases nk _ hadj with h | h
          · rw [S.eq0 (by omega) (by omega)] at h; omega
          · rw [S.eq0 (by omega) (by omega)] at h; omega
        · exact absurd hadj (ni _ _ (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [Nat.add_zero, Nat.sub_zero]; rw [S.cn]; exact h10
      · rw [show 1 + (k - 1) = k by omega, show n - (n - a - 1) = a + 1 by omega]; exact hka1
  · intro s t hs ht
    refine ⟨fun h => ?_, ?_⟩
    · rw [S.eq0 (by omega) (by omega)] at h; omega
    · rw [S.adj0 (by omega) (by omega)]; omega
end w6
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ip_app3 {G : SimpleGraph V} {A B D : ℕ → V} {la lb ld : ℕ} (hA : IP G A la)
    (hB : IP G B lb) (hD : IP G D ld)
    (dAB : ∀ i j, i ≤ la → j ≤ lb → A i ≠ B j)
    (cAB : ∀ i j, i ≤ la → j ≤ lb → G.Adj (A i) (B j) → i = la ∧ j = 0)
    (jAB : G.Adj (A la) (B 0))
    (dAD : ∀ i j, i ≤ la → j ≤ ld → A i ≠ D j)
    (cAD : ∀ i j, i ≤ la → j ≤ ld → ¬ G.Adj (A i) (D j))
    (dBD : ∀ i j, i ≤ lb → j ≤ ld → B i ≠ D j)
    (cBD : ∀ i j, i ≤ lb → j ≤ ld → G.Adj (B i) (D j) → i = lb ∧ j = 0)
    (jBD : G.Adj (B lb) (D 0)) :
    IP G (app (app A la B) (la + lb + 1) D) (la + lb + 1 + ld + 1) := by
  have h1 := ip_app hA hB dAB cAB jAB
  refine ip_app h1 hD ?_ ?_ ?_
  · intro i j hi hj
    by_cases h : i ≤ la
    · rw [app_le h]; exact dAD i j h hj
    · rw [app_gt (by omega)]; exact dBD _ j (by omega) hj
  · intro i j hi hj hadj
    by_cases h : i ≤ la
    · rw [app_le h] at hadj; exact absurd hadj (cAD i j h hj)
    · rw [app_gt (by omega)] at hadj
      have := cBD _ j (by omega) hj hadj
      omega
  · rw [app_gt (by omega), show la + lb + 1 - la - 1 = lb by omega]; exact jBD
theorem app3_A {A B D : ℕ → V} {la lb t : ℕ} (h : t ≤ la) :
    app (app A la B) (la + lb + 1) D t = A t := by
  rw [app_le (by omega), app_le h]
theorem app3_B {A B D : ℕ → V} {la lb t : ℕ} (h1 : la < t) (h2 : t ≤ la + lb + 1) :
    app (app A la B) (la + lb + 1) D t = B (t - la - 1) := by
  rw [app_le h2, app_gt h1]
theorem app3_D {A B D : ℕ → V} {la lb t : ℕ} (h : la + lb + 1 < t) :
    app (app A la B) (la + lb + 1) D t = D (t - (la + lb + 1) - 1) := by
  rw [app_gt h]
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem path_idx {L : List V} {x1 x2 : V} {fs : List V} (hL : L = x1 :: fs ++ [x2]) :
    L.getD 0 x1 = x1 ∧ L.getD (fs.length + 1) x1 = x2 ∧
      ∀ i (hi : i < fs.length), L.getD (i + 1) x1 = fs[i] := by
  subst hL
  refine ⟨by simp, ?_, fun i hi => ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]; simp
  · simp only [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
section br
variable [Fintype V] [DecidableEq V]
theorem bridge16c (G : SimpleGraph V) (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y) :
    ∃ (c : ℕ → V) (n : ℕ) (P : ℕ → Bool) (p : ℕ → V) (m : ℕ),
      Std G Y c n P p fs.length m ∧
      (∀ u, u ∈ cl ↔ ∃ t, t < n ∧ c t = u) ∧ (∀ t, c t ∈ cl) ∧
      (∀ a b, SameWheelParity G cl Y (c a) (c b) ↔ P a = P b) ∧
      (∀ f, f ∈ fs ↔ ∃ i, 1 ≤ i ∧ i ≤ fs.length ∧ p i = f) ∧
      (∀ f, f ∈ fs.dropLast ↔ ∃ i, 1 ≤ i ∧ i + 1 ≤ fs.length ∧ p i = f) ∧
      (∀ f, f ∈ fs.tail ↔ ∃ i, 2 ≤ i ∧ i ≤ fs.length ∧ p i = f) ∧
      (∀ i (hi : i < fs.length), p (i + 1) = fs[i]) ∧ c 0 = x1 ∧ c m = x2 := by
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  set n := cl.length with hn
  have hn6 : 6 ≤ n := hW.2.1
  have hR := wh_rimHole hW x1
  obtain ⟨i0, hi0, e0⟩ := (mem_iff_rim x1).mp hx1
  obtain ⟨m, hm, em⟩ := rel_pos hW x1 i0 hx2
  set k := fs.length with hkdef
  set L := x1 :: fs ++ [x2] with hL
  obtain ⟨p0, pk, pi⟩ := path_idx hL
  have hIP := IP_of_isInducedPath hP x1
  have hlen : L.length - 1 = k + 1 := by simp [hL, hkdef]
  rw [hlen] at hIP
  have hYc : ∀ v ∈ cl, v ∉ Y := hW.2.2.2.2.1
  let c : ℕ → V := fun t => rim cl x1 (i0 + t)
  let P : ℕ → Bool := fun t => decide (ecnt G (yf Y) (rim cl x1) 0 (i0 + t) % 2 = 1)
  have hPeq : ∀ a b, SameWheelParity G cl Y (c a) (c b) ↔ P a = P b := by
    intro a b
    rw [swp_rel hB hW x1]
    simp only [P, decide_eq_decide]
    omega
  have hcY : ∀ t, c t ∉ Y := fun t => hYc _ (rim_mem hne x1 _)
  have hxc : ∀ t, XC G (yf Y) (c t) ↔ IsCompleteTo G (c t) Y := fun t => by
    rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨hcY t, h⟩⟩
  have hx12' : x1 ≠ x2 := by
    intro h
    have hnd : L.Nodup := hP.2.1
    rw [hL] at hnd
    simp at hnd
    exact hnd.1.2 h
  have hm2 : 2 ≤ m ∧ m + 2 ≤ n := by
    have hc0 : rim cl x1 (i0 + 0) = x1 := by simpa using e0
    have ha := rel_adj hW x1 i0 (s := 0) (s' := m) (by omega) hm
    rw [hc0, em] at ha
    refine ⟨?_, ?_⟩
    · by_contra h
      rcases (show m = 0 ∨ m = 1 by omega) with h' | h'
      · subst h'; exact hx12' (by rw [← hc0, ← em])
      · exact hx12 (ha.mpr (Or.inl (by omega)))
    · by_contra h
      exact hx12 (ha.mpr (by omega))
  have hoff : ∀ i t, 1 ≤ i → i ≤ k → L.getD i x1 ≠ c t := by
    intro i t h1 h2 h
    have := pi (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    exact hfC (fs[i - 1]'(by omega)) (List.getElem_mem _) (by rw [← this, h]; exact rim_mem hne x1 _)
  have hpf : ∀ i, 1 ≤ i → i ≤ k → L.getD i x1 ∈ fs := by
    intro i h1 h2
    have := pi (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    rw [this]; exact List.getElem_mem _
  refine ⟨c, n, P, fun t => L.getD t x1, m, ?_, ?_, fun t => rim_mem hne x1 _, hPeq, ?_, ?_, ?_, pi, ?_, ?_⟩
  · refine ⟨⟨hG, hW.2.2.1, hW.2.2.2.1, hR.shift i0, hn6, hcY, fun t => ?_, fun t => ?_, ?_⟩,
      hIP, hk, ?_, ?_, hm2.1, hm2.2, ?_, hoff, fun i h1 h2 => hfY _ (hpf i h1 h2),
      fun i h1 h2 => hfn _ (hpf i h1 h2)⟩
    · simp only [P, decide_eq_decide]
      rw [pot_mod hB hW x1, pot_mod hB hW x1 (i0 + t), show i0 + (t + n) = (i0 + t) + n by ring,
        Nat.add_mod_right]
    · have h1 : P (t + 1) ≠ P t ↔ ecnt G (yf Y) (rim cl x1) 0 (i0 + t + 1) % 2 ≠
          ecnt G (yf Y) (rim cl x1) 0 (i0 + t) % 2 := by
        simp only [P, ne_eq, decide_eq_decide, show i0 + (t + 1) = i0 + t + 1 by ring]; omega
      rw [h1, hxc, hxc]
      show _ ↔ IsCompleteTo G (rim cl x1 (i0 + t)) Y ∧ IsCompleteTo G (rim cl x1 (i0 + (t + 1))) Y
      rw [show i0 + (t + 1) = i0 + t + 1 by ring]
      constructor
      · intro h; exact edge_complete_of_opp hW x1 _ h
      · intro h; exact pot_edge hW x1 _ h.1 h.2
    · obtain ⟨-, -, -, -, -, i, j, hi, hj, hij, hij1, hji1, hri, hrj⟩ := hW
      rw [rec_iff_xc hne x1 hYc] at hri hrj
      obtain ⟨-, ei⟩ := rot_idx hR i0 i
      obtain ⟨-, ej⟩ := rot_idx hR i0 j
      have ei1 := hR.succ_congr ei
      have ej1 := hR.succ_congr ej
      rw [Nat.add_assoc] at ei1 ej1
      have d1 : rim cl x1 i ≠ rim cl x1 j := fun h => hij (by
        have := hR.inj _ _ h; rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this)
      have d2 : rim cl x1 i ≠ rim cl x1 (j + 1) := fun h => hji1 (by
        have := hR.inj _ _ h; rwa [Nat.mod_eq_of_lt hi] at this)
      have d3 : rim cl x1 (i + 1) ≠ rim cl x1 j := fun h => hij1 (by
        have := hR.inj _ _ h; rwa [Nat.mod_eq_of_lt hj] at this)
      have d4 : rim cl x1 (i + 1) ≠ rim cl x1 (j + 1) := fun h => hij (by
        have := hR.inj _ _ h
        rw [succ_mod_eq' hi, succ_mod_eq' hj] at this
        split_ifs at this <;> omega)
      refine ⟨(i + n - i0 % n) % n, (j + n - i0 % n) % n, ?_⟩
      simp only [c]
      rw [ei, ej, ei1, ej1]
      exact ⟨hri.1, hri.2, hrj.1, hrj.2, d1, d2, d3, d4⟩
    · show L.getD 0 x1 = rim cl x1 (i0 + 0); rw [p0, Nat.add_zero, e0]
    · show L.getD (k + 1) x1 = rim cl x1 (i0 + m); rw [pk, em]
    · intro h
      apply hpar
      rw [← e0, ← em]
      have := (hPeq m 0).mpr h
      have h2 : SameWheelParity G cl Y (rim cl x1 (i0 + m)) (rim cl x1 (i0 + 0)) := this
      unfold SameWheelParity at h2 ⊢; exact Or.comm.mp h2
  · intro u
    constructor
    · intro hu
      obtain ⟨s, hs, es⟩ := rel_pos hW x1 i0 hu
      exact ⟨s, hs, es⟩
    · rintro ⟨t, -, rfl⟩; exact rim_mem hne x1 _
  · intro f
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, by omega, by omega, pi i hi⟩
    · rintro ⟨i, h1, h2, rfl⟩
      exact ⟨i - 1, by omega, by have := pi (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at this; exact this.symm⟩
  · intro f
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast]
      exact ⟨i + 1, by omega, by omega, pi i (by omega)⟩
    · rintro ⟨i, h1, h2, rfl⟩
      refine ⟨i - 1, by rw [List.length_dropLast]; omega, ?_⟩
      rw [List.getElem_dropLast]
      have := pi (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at this; exact this.symm
  · intro f
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.length_tail] at hi
      rw [List.getElem_tail]
      exact ⟨i + 2, by omega, by omega, pi (i + 1) (by omega)⟩
    · rintro ⟨i, h1, h2, rfl⟩
      refine ⟨i - 2, by rw [List.length_tail]; omega, ?_⟩
      rw [List.getElem_tail]
      have := pi (i - 2 + 1) (by omega); rw [show i - 2 + 1 + 1 = i by omega] at this; exact this.symm
  · show rim cl x1 (i0 + 0) = x1; rw [Nat.add_zero, e0]
  · exact em
end br
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
def qcyc (u v : V) (g1 g2 : ℕ → V) (l1 l2 e2 : ℕ) (t : ℕ) : V :=
  if t < l2 - e2 then g2 (e2 + 1 + t) else if t = l2 - e2 then u
  else if t ≤ l2 - e2 + l1 + 1 then g1 (t - (l2 - e2) - 1)
  else if t = l2 - e2 + l1 + 2 then v else g2 (t - (l2 - e2 + l1 + 3))
theorem qcyc_cls (u v : V) (g1 g2 : ℕ → V) (l1 l2 e2 : ℕ) (t : ℕ) :
    (t < l2 - e2 ∧ qcyc u v g1 g2 l1 l2 e2 t = g2 (e2 + 1 + t)) ∨
    (t = l2 - e2 ∧ qcyc u v g1 g2 l1 l2 e2 t = u) ∨
    (l2 - e2 < t ∧ t ≤ l2 - e2 + l1 + 1 ∧ qcyc u v g1 g2 l1 l2 e2 t = g1 (t - (l2 - e2) - 1)) ∨
    (t = l2 - e2 + l1 + 2 ∧ qcyc u v g1 g2 l1 l2 e2 t = v) ∨
    (l2 - e2 + l1 + 2 < t ∧ qcyc u v g1 g2 l1 l2 e2 t = g2 (t - (l2 - e2 + l1 + 3))) := by
  unfold qcyc
  by_cases h1 : t < l2 - e2
  · left; exact ⟨h1, by rw [if_pos h1]⟩
  by_cases h2 : t = l2 - e2
  · right; left; exact ⟨h2, by rw [if_neg h1, if_pos h2]⟩
  by_cases h3 : t ≤ l2 - e2 + l1 + 1
  · right; right; left; exact ⟨by omega, h3, by rw [if_neg h1, if_neg h2, if_pos h3]⟩
  by_cases h4 : t = l2 - e2 + l1 + 2
  · right; right; right; left; exact ⟨h4, by rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]⟩
  right; right; right; right; exact ⟨by omega, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]⟩
theorem quad153 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Y : Set V} (hF : F6 G)
    (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y)
    {u v : V} {g1 g2 f : ℕ → V} {l1 l2 e1 e2 L : ℕ}
    (h1 : IP G g1 l1) (h2 : IP G g2 l2) (he1 : e1 < l1) (he2 : e2 < l2)
    (huv : u ≠ v)
    (hu1 : ∀ t, t ≤ l1 → u ≠ g1 t) (hu2 : ∀ t, t ≤ l2 → u ≠ g2 t)
    (hv1 : ∀ t, t ≤ l1 → v ≠ g1 t) (hv2 : ∀ t, t ≤ l2 → v ≠ g2 t)
    (d12 : ∀ s t, s ≤ l1 → t ≤ l2 → g1 s ≠ g2 t)
    (n12 : ∀ s t, s ≤ l1 → t ≤ l2 → ¬ G.Adj (g1 s) (g2 t))
    (au1 : ∀ t, t ≤ l1 → (G.Adj u (g1 t) ↔ t = 0))
    (au2 : ∀ t, t ≤ l2 → (G.Adj u (g2 t) ↔ t = l2))
    (av1 : ∀ t, t ≤ l1 → (G.Adj v (g1 t) ↔ t = l1))
    (av2 : ∀ t, t ≤ l2 → (G.Adj v (g2 t) ↔ t = 0))
    (uX : u ∉ yf Y) (vX : v ∉ yf Y) (g1X : ∀ t, t ≤ l1 → g1 t ∉ yf Y)
    (g2X : ∀ t, t ≤ l2 → g2 t ∉ yf Y)
    (uxc : ¬ XC G (yf Y) u) (vxc : ¬ XC G (yf Y) v)
    (x1 : ∀ t, t ≤ l1 → (XC G (yf Y) (g1 t) ↔ (t = e1 ∨ t = e1 + 1)))
    (x2 : ∀ t, t ≤ l2 → (XC G (yf Y) (g2 t) ↔ (t = e2 ∨ t = e2 + 1)))
    (hf : IP G f L) (hL : 1 ≤ L) (hf0 : f 0 = u) (hfL : f L = v)
    (fX : ∀ t, t ≤ L → f t ∉ yf Y) (fxc : ∀ t, t ≤ L → ¬ XC G (yf Y) (f t))
    (fd1 : ∀ t s, 0 < t → t < L → s ≤ l1 → f t ≠ g1 s)
    (fd2 : ∀ t s, 0 < t → t < L → s ≤ l2 → f t ≠ g2 s)
    (fn1 : ∀ t s, 0 < t → t < L → s ≤ l1 → ¬ G.Adj (f t) (g1 s))
    (fn2 : ∀ t s, 0 < t → t < L → s ≤ l2 → ¬ G.Adj (f t) (g2 s)) : False := by
  have hA0 : 0 < l2 - e2 := by omega
  have cls := qcyc_cls u v g1 g2 l1 l2 e2
  have adjs : ∀ x y : V, G.Adj x y ↔ G.Adj y x := fun x y => ⟨fun h => h.symm, fun h => h.symm⟩
  have fu : ∀ t, 0 < t → t < L → f t ≠ u := fun t h0 hL' h => by
    have := hf.inj t 0 (by omega) (by omega) (h.trans hf0.symm); omega
  have fv : ∀ t, 0 < t → t < L → f t ≠ v := fun t h0 hL' h => by
    have := hf.inj t L (by omega) le_rfl (h.trans hfL.symm); omega
  refine S153.false (G := G) (Y := Y) (c := qcyc u v g1 g2 l1 l2 e2) (n := l1 + l2 + 4) (ch := l2 - e2) (i := l2 - e2 + 1 + e1)
    (cj := l2 - e2 + l1 + 2) (f := f) (L := L) ⟨hA0, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hf,
      ?_, ?_, fX, fxc, ?_, ?_⟩ hF hYne hYc
  · 
    intro a b ha hb hab
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;>
    rcases cls b with ⟨b1, eb⟩ | ⟨b1, eb⟩ | ⟨b1, b2, eb⟩ | ⟨b1, eb⟩ | ⟨b1, eb⟩ <;>
    rw [ea, eb] at hab <;>
    first
    | omega
    | (have := h2.inj _ _ (by omega) (by omega) hab; omega)
    | (have := h1.inj _ _ (by omega) (by omega) hab; omega)
    | exact absurd hab.symm (hu2 _ (by omega))
    | exact absurd hab (hu2 _ (by omega))
    | exact absurd hab.symm (hv2 _ (by omega))
    | exact absurd hab (hv2 _ (by omega))
    | exact absurd hab.symm (hu1 _ (by omega))
    | exact absurd hab (hu1 _ (by omega))
    | exact absurd hab.symm (hv1 _ (by omega))
    | exact absurd hab (hv1 _ (by omega))
    | exact absurd hab (d12 _ _ (by omega) (by omega))
    | exact absurd hab.symm (d12 _ _ (by omega) (by omega))
    | exact absurd hab huv
    | exact absurd hab.symm huv
  · 
    intro a b ha hb hn1 hn2
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;>
    rcases cls b with ⟨b1, eb⟩ | ⟨b1, eb⟩ | ⟨b1, b2, eb⟩ | ⟨b1, eb⟩ | ⟨b1, eb⟩ <;>
    rw [ea, eb] <;>
    first
    | (rw [h2.adj _ _ (by omega) (by omega)]; omega)
    | (rw [h1.adj _ _ (by omega) (by omega)]; omega)
    | (rw [au1 _ (by omega)]; omega)
    | (rw [adjs, au1 _ (by omega)]; omega)
    | (rw [au2 _ (by omega)]; omega)
    | (rw [adjs, au2 _ (by omega)]; omega)
    | (rw [av1 _ (by omega)]; omega)
    | (rw [adjs, av1 _ (by omega)]; omega)
    | (rw [av2 _ (by omega)]; omega)
    | (rw [adjs, av2 _ (by omega)]; omega)
    | (simp only [SimpleGraph.irrefl, false_iff]; omega)
    | (rw [iff_false_intro (n12 _ _ (by omega) (by omega))]; simp only [false_iff]; omega)
    | (rw [adjs, iff_false_intro (n12 _ _ (by omega) (by omega))]; simp only [false_iff]; omega)
    | (exfalso; omega)
  · 
    intro a ha
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;> rw [ea] <;>
    first
    | exact uX | exact vX | exact g1X _ (by omega) | exact g2X _ (by omega)
  · 
    intro a ha
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;> rw [ea] <;>
    first
    | (rw [x2 _ (by omega)]; omega)
    | (rw [x1 _ (by omega)]; omega)
    | (rw [iff_false_intro uxc]; simp only [false_iff]; omega)
    | (rw [iff_false_intro vxc]; simp only [false_iff]; omega)
  · rw [hf0]; rcases cls (l2 - e2) with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;>
      first | omega | exact ea.symm
  · rw [hfL]
    rcases cls (l2 - e2 + l1 + 2) with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;>
      first | omega | exact ea.symm
  · intro t a h0 htL ha
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;> rw [ea] <;>
    first
    | exact fu t h0 htL | exact fv t h0 htL | exact fd1 t _ h0 htL (by omega)
    | exact fd2 t _ h0 htL (by omega)
  · intro t a h0 htL ha hach hacj
    rcases cls a with ⟨a1, ea⟩ | ⟨a1, ea⟩ | ⟨a1, a2, ea⟩ | ⟨a1, ea⟩ | ⟨a1, ea⟩ <;> rw [ea] <;>
    first
    | omega | exact fn1 t _ h0 htL (by omega) | exact fn2 t _ h0 htL (by omega)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ip_one {H : SimpleGraph V} (v : V) : IP H (fun _ => v) 0 :=
  ⟨fun a b ha hb _ => by omega, fun a b ha hb => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst a; subst b; simp⟩
section f1pre
variable [Fintype V]
theorem Std.p_seg {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
    {p : ℕ → V} {k m : ℕ} (S : Std G Y c n P p k m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) :
    IP G (fun t => p (i + t)) (j - i) := S.hp.sub i j hij hj
theorem Std.p_pre {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
    {p : ℕ → V} {k m : ℕ} (S : Std G Y c n P p k m) : IP G p k :=
  ip_congr (S.hp.sub 0 k (by omega) (by omega)) (fun t _ => by simp only [Nat.zero_add])
theorem Std.adj_km {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
    {p : ℕ → V} {k m : ℕ} (S : Std G Y c n P p k m) : G.Adj (p k) (c m) := by
  rw [← S.pm]; exact (S.p_adj (by omega) le_rfl).mpr (Or.inl rfl)
theorem Std.adj_10 {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
    {p : ℕ → V} {k m : ℕ} (S : Std G Y c n P p k m) : G.Adj (p 1) (c 0) := by
  have := S.k2
  rw [← S.p0]; exact (S.p_adj (by omega) (by omega)).mpr (Or.inr rfl)
end f1pre
section f1
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Std.arcF (S : Std G Y c n P p k m) {a L : ℕ} (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n)
    (hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t))
    (h1 : ∀ s, s ≤ L → (G.Adj (p 1) (c (a + s)) ↔ s = 0))
    (hk : ∀ s, s ≤ L → (G.Adj (p k) (c (a + s)) ↔ s = L)) :
    Even (L + (k - 1)) ∧ (P (a + L) ≠ P a → ∃ s, s < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = s ∨ s' = s + 1))) := by
  have hk2 := S.k2
  refine S.arc_hole (q := fun t => p (1 + t)) (r := k - 1) (S.p_seg (i := 1) (j := k) (by omega) (by omega))
    hL1 hLn (by omega) (fun t s ht => S.off _ s (by omega) (by omega))
    (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega)) ?_
  intro t s ht hs
  show G.Adj (p _) (c _) ↔ _
  by_cases t0 : t = 0
  · subst t0; rw [Nat.add_zero, h1 s hs]; omega
  by_cases tk : t = k - 1
  · subst tk; rw [show 1 + (k - 1) = k by omega, hk s hs]; omega
  · rw [iff_false_intro (hi (1 + t) _ (by omega) (by omega))]; simp only [false_iff]; omega
theorem Std.arcR (S : Std G Y c n P p k m) {a L : ℕ} (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n)
    (hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t))
    (hk : ∀ s, s ≤ L → (G.Adj (p k) (c (a + s)) ↔ s = 0))
    (h1 : ∀ s, s ≤ L → (G.Adj (p 1) (c (a + s)) ↔ s = L)) :
    Even (L + (k - 1)) ∧ (P (a + L) ≠ P a → ∃ s, s < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = s ∨ s' = s + 1))) := by
  have hk2 := S.k2
  have hq : IP G (fun t => p (k - t)) (k - 1) :=
    ip_congr (S.p_seg (i := 1) (j := k) (by omega) (by omega)).rev (fun t ht => by show p _ = p _; congr 1; omega)
  refine S.arc_hole (q := fun t => p (k - t)) (r := k - 1) hq
    hL1 hLn (by omega) (fun t s ht => S.off _ s (by omega) (by omega))
    (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega)) ?_
  intro t s ht hs
  show G.Adj (p _) (c _) ↔ _
  by_cases t0 : t = 0
  · subst t0; rw [Nat.sub_zero, hk s hs]; omega
  by_cases tk : t = k - 1
  · subst tk; rw [show k - (k - 1) = 1 by omega, h1 s hs]; omega
  · rw [iff_false_intro (hi (k - t) _ (by omega) (by omega))]; simp only [false_iff]; omega
theorem Std.fin5C [DecidableEq V] (S : Std G Y c n P p k m)
    (h1 : ∀ t, G.Adj (p 1) (c t) → c t = c 0)
    (h2 : ∀ t, G.Adj (p k) (c t) → P t = P m)
    (hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t))
    {b : ℕ} (hb4 : 4 ≤ b) (hbn : b + 1 ≤ n)
    (hbN : G.Adj (p k) (c b)) (bmax : ∀ t, b < t → t < n → ¬ G.Adj (p k) (c t))
    (hXb : ∀ t, b ≤ t → t ≤ n → (XC G (yf Y) (c t) ↔ (t = n - 1 ∨ t = n)))
    (Ev2 : Even (n - b + (k - 1)))
    {π : ℕ → ℕ} {d : ℕ} (hg : IP G (fun j => c (π j)) d)
    (hπ : ∀ j, j ≤ d → 2 ≤ π j ∧ π j + 2 ≤ b)
    (hgX : ∀ j, j ≤ d → (XC G (yf Y) (c (π j)) ↔ j = d))
    (hgN : ∀ j, 1 ≤ j → j ≤ d → ¬ G.Adj (p k) (c (π j)))
    (hg0 : G.Adj (p k) (c (π 0))) : False := by
  have hk := S.k2
  have hn := S.n6
  have hm2 := S.m2
  have hmn := S.mn
  have hpar := S.par
  have N0 : ∀ t, t ≤ n → (t = 0 ∨ t = n) → ¬ G.Adj (p k) (c t) := by
    intro t ht h hA
    have := h2 t hA
    rcases h with rfl | rfl
    · exact hpar this.symm
    · rw [S.Pn] at this; exact hpar this.symm
  have X0 : XC G (yf Y) (c 0) := by
    have := (hXb n (by omega) le_rfl).mpr (Or.inr rfl); rwa [S.cn] at this
  have hA : IP G (fun t => c (n - 1 - t)) (n - 1 - b) := S.bwd (by omega) (by omega)
  have hP1 := ip_app3 hA (ip_one (H := G) (p k)) hg
    (fun i j hi' hj => (S.off k _ (by omega) le_rfl).symm)
    (fun i j hi' hj h => by
      refine ⟨?_, by omega⟩
      by_contra hne
      exact bmax (n - 1 - i) (by omega) (by omega) h.symm)
    (by show G.Adj (c _) (p k); rw [show n - 1 - (n - 1 - b) = b by omega]; exact hbN.symm)
    (fun i j hi' hj h => by
      have := hπ j hj
      rw [S.eq0 (by omega) (by omega)] at h; omega)
    (fun i j hi' hj h => by
      have := hπ j hj
      rw [S.adj0 (by omega) (by omega)] at h; omega)
    (fun i j hi' hj => S.off k _ (by omega) le_rfl)
    (fun i j hi' hj h => by
      refine ⟨by omega, ?_⟩
      by_contra hne
      exact hgN j (by omega) hj h)
    (by simpa using hg0)
  set la := n - 1 - b with hla
  have qA : ∀ t, t ≤ la → app (app (fun t => c (n - 1 - t)) la (fun _ => p k)) (la + 0 + 1)
      (fun j => c (π j)) t = c (n - 1 - t) := fun t h => by unfold app; rw [if_pos (by omega), if_pos h]
  have qB : ∀ t, la < t → t ≤ la + 0 + 1 → app (app (fun t => c (n - 1 - t)) la (fun _ => p k))
      (la + 0 + 1) (fun j => c (π j)) t = p k := fun t h h' => by
    unfold app; rw [if_pos h', if_neg (by omega)]
  have qD : ∀ t, la + 0 + 1 < t → app (app (fun t => c (n - 1 - t)) la (fun _ => p k))
      (la + 0 + 1) (fun j => c (π j)) t = c (π (t - (la + 0 + 1) - 1)) := fun t h => by
    unfold app; rw [if_neg (by omega)]
  have ev1 : Even (la + 0 + 1 + d + 1) := by
    refine S.path_even hP1 (by omega) ?_ ?_ ?_ ?_ X0 ?_
    · intro t ht
      rcases Nat.lt_or_ge la t with h | h
      · rcases Nat.lt_or_ge (la + 0 + 1) t with h' | h'
        · rw [qD t h']; exact S.cX _
        · rw [qB t h h']; exact S.pX (by omega) le_rfl
      · rw [qA t h]; exact S.cX _
    · rw [qA 0 (by omega), Nat.sub_zero]
      exact (hXb (n - 1) (by omega) (by omega)).mpr (Or.inl rfl)
    · rw [qD _ (by omega), show la + 0 + 1 + d + 1 - (la + 0 + 1) - 1 = d by omega]
      exact (hgX d le_rfl).mpr rfl
    · intro t h0 ht
      rcases Nat.lt_or_ge la t with h | h
      · rcases Nat.lt_or_ge (la + 0 + 1) t with h' | h'
        · rw [qD t h', hgX _ (by omega)]; omega
        · rw [qB t h h']; exact S.pnx (by omega) le_rfl
      · rw [qA t h, hXb _ (by omega) (by omega)]; omega
    · intro t h0 ht hadj
      rcases Nat.lt_or_ge la t with h | h
      · rcases Nat.lt_or_ge (la + 0 + 1) t with h' | h'
        · rw [qD t h'] at hadj
          have := hπ (t - (la + 0 + 1) - 1) (by omega)
          rw [S.adj0 (by omega) (by omega)] at hadj; omega
        · rw [qB t h h'] at hadj; exact N0 0 (by omega) (Or.inl rfl) hadj.symm
      · rw [qA t h] at hadj
        rw [S.adj0 (by omega) (by omega)] at hadj; omega
  have hP2 := ip_app S.p_pre hg
    (fun i j hi' hj h => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [S.p0, S.eq0 (by omega) (by have := hπ j hj; omega)] at h
        have := hπ j hj; omega
      · exact S.off i _ hi0 hi' h)
    (fun i j hi' hj h => by
      have hpj := hπ j hj
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [S.p0, S.adj0 (by omega) (by omega)] at h; omega
      by_cases i1 : i = 1
      · subst i1
        have := h1 _ h
        rw [S.eq0 (by omega) (by omega)] at this; omega
      by_cases ik : i = k
      · subst ik
        refine ⟨rfl, ?_⟩
        by_contra hj0
        exact hgN j (by omega) hj h
      · exact absurd h (hi i _ (by omega) (by omega)))
    hg0
  have hodd : Odd (k + d + 1) := by
    obtain ⟨r1, hr1⟩ := ev1
    obtain ⟨r2, hr2⟩ := Ev2
    exact ⟨(k + d) / 2, by omega⟩
  have hX2 : ∀ t, t ≤ k + d + 1 → app p k (fun j => c (π j)) t ∉ yf Y := by
    intro t ht
    unfold app
    split_ifs with h
    · rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [S.p0]; exact S.cX _
      · exact S.pX h0 h
    · exact S.cX _
  have hint2 : ∀ t, 0 < t → t < k + d + 1 → ¬ XC G (yf Y) (app p k (fun j => c (π j)) t) := by
    intro t h0 ht
    unfold app
    split_ifs with h
    · exact S.pnx h0 h
    · simp only; rw [hgX _ (by omega)]; omega
  have h0X : XC G (yf Y) (app p k (fun j => c (π j)) 0) := by
    unfold app; rw [if_pos (Nat.zero_le _), S.p0]; exact X0
  have hlX : XC G (yf Y) (app p k (fun j => c (π j)) (k + d + 1)) := by
    unfold app; rw [if_neg (by omega), show k + d + 1 - k - 1 = d by omega]
    exact (hgX d le_rfl).mpr rfl
  have h3 := S.len3 hP2 (by omega) hodd hX2 h0X hlX hint2
  have hk2 : k = 2 := by omega
  have hd0 : d = 0 := by omega
  obtain ⟨t, htn, hXt, hne, hPt⟩ := S.wheel_par 0
  obtain ⟨j, hj0, hj3, hadj⟩ := S.path_adj hP2 (by omega) (by rw [h3]; decide) hX2 h0X hlX hint2 hXt
  rw [h3] at hj3
  unfold app at hadj
  rw [if_pos (by omega)] at hadj
  rcases (show j = 1 ∨ j = k by omega) with rfl | rfl
  · exact hne (h1 t hadj.symm)
  · exact hpar ((h2 t hadj.symm).symm.trans hPt)
end f1
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ip_two {H : SimpleGraph V} {x y : V} (h : H.Adj x y) :
    IP H (fun t => if t = 0 then x else y) 1 := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp at hij ⊢
    · exact absurd hij (H.ne_of_adj h)
    · exact absurd hij.symm (H.ne_of_adj h)
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [h, h.symm]
structure PD [Fintype V] (G : SimpleGraph V) (Y : Set V) (c : ℕ → V) (n : ℕ) (P : ℕ → Bool)
    (p : ℕ → V) (k : ℕ) (α : Bool) : Prop extends Rim G Y c n P where
  hq : IP G (fun t => p (1 + t)) (k - 1)
  k2 : 2 ≤ k
  off : ∀ i t, 1 ≤ i → i ≤ k → p i ≠ c t
  pY : ∀ i, 1 ≤ i → i ≤ k → p i ∉ Y
  pnc : ∀ i, 1 ≤ i → i ≤ k → ¬ IsCompleteTo G (p i) Y
  hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t)
  hA : ∀ t, G.Adj (p 1) (c t) → P t = α
  hB : ∀ t, G.Adj (p k) (c t) → P t ≠ α
section pd
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k : ℕ} {α : Bool}
theorem PD.pX (S : PD G Y c n P p k α) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) : p i ∉ yf Y := by
  rw [mem_yf]; exact S.pY i h1 h2
theorem PD.pnx (S : PD G Y c n P p k α) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    ¬ XC G (yf Y) (p i) := fun h => S.pnc i h1 h2 (xc_iff.mp h).2
theorem PD.shift (S : PD G Y c n P p k α) (s : ℕ) :
    PD G Y (fun t => c (s + t)) n (fun t => P (s + t)) p k α :=
  { S.toRim.shift s with
    hq := S.hq, k2 := S.k2, off := fun i t h1 h2 => S.off i _ h1 h2, pY := S.pY, pnc := S.pnc,
    hi := fun i t h1 h2 => S.hi i _ h1 h2, hA := fun t h => S.hA _ h,
    hB := fun t h => S.hB _ h }
theorem PD.p1k (S : PD G Y c n P p k α) : p 1 ≠ p k := fun h => by
  have := S.k2
  have := S.hq.inj 0 (k - 1) (by omega) le_rfl (by
    show p (1 + 0) = p (1 + (k - 1)); rw [show 1 + (k - 1) = k by omega, Nat.add_zero]; exact h)
  omega
theorem PD.arcF (S : PD G Y c n P p k α) {a L : ℕ} (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n)
    (hQ : ∀ s, s ≤ L → (G.Adj (p 1) (c (a + s)) ↔ s = 0) ∧ (G.Adj (p k) (c (a + s)) ↔ s = L)) :
    Even (L + (k - 1)) ∧ ∃ e, e < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = e ∨ s' = e + 1)) := by
  have hk2 := S.k2
  have H := S.arc_hole (a := a) (L := L) (q := fun t => p (1 + t)) (r := k - 1) S.hq
    hL1 hLn (by omega) (fun t s ht => S.off _ s (by omega) (by omega))
    (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega)) (by
      intro t s ht hs
      show G.Adj (p _) (c _) ↔ _
      by_cases t0 : t = 0
      · subst t0; rw [Nat.add_zero, (hQ s hs).1]; omega
      by_cases tk : t = k - 1
      · subst tk; rw [show 1 + (k - 1) = k by omega, (hQ s hs).2]; omega
      · rw [iff_false_intro (S.hi (1 + t) _ (by omega) (by omega))]; simp only [false_iff]; omega)
  refine ⟨H.1, H.2 ?_⟩
  have e1 := S.hA a (by have := (hQ 0 (by omega)).1; rw [Nat.add_zero] at this; exact this.mpr rfl)
  have e2 := S.hB (a + L) ((hQ L le_rfl).2.mpr rfl)
  rw [e1]; exact e2
theorem PD.arcR (S : PD G Y c n P p k α) {a L : ℕ} (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n)
    (hR : ∀ s, s ≤ L → (G.Adj (p k) (c (a + s)) ↔ s = 0) ∧ (G.Adj (p 1) (c (a + s)) ↔ s = L)) :
    Even (L + (k - 1)) ∧ ∃ e, e < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = e ∨ s' = e + 1)) := by
  have hk2 := S.k2
  have hq : IP G (fun t => p (k - t)) (k - 1) :=
    ip_congr S.hq.rev (fun t ht => by show p _ = p _; congr 1; omega)
  have H := S.arc_hole (a := a) (L := L) (q := fun t => p (k - t)) (r := k - 1) hq
    hL1 hLn (by omega) (fun t s ht => S.off _ s (by omega) (by omega))
    (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega)) (by
      intro t s ht hs
      show G.Adj (p _) (c _) ↔ _
      by_cases t0 : t = 0
      · subst t0; rw [Nat.sub_zero, (hR s hs).1]; omega
      by_cases tk : t = k - 1
      · subst tk; rw [show k - (k - 1) = 1 by omega, (hR s hs).2]; omega
      · rw [iff_false_intro (S.hi (k - t) _ (by omega) (by omega))]; simp only [false_iff]; omega)
  refine ⟨H.1, H.2 ?_⟩
  have e1 := S.hB a (by have := (hR 0 (by omega)).1; rw [Nat.add_zero] at this; exact this.mpr rfl)
  have e2 := S.hA (a + L) ((hR L le_rfl).2.mpr rfl)
  rw [e2]; exact fun h => e1 h.symm
theorem PD.six153 [DecidableEq V] (S : PD G Y c n P p k α) (hk2 : k = 2) {a b a' b' : ℕ}
    (hab : G.Adj (c a) (c b)) (hab' : G.Adj (c a') (c b'))
    (hd : ∀ x y, (x = a ∨ x = b) → (y = a' ∨ y = b') → c x ≠ c y ∧ ¬ G.Adj (c x) (c y))
    (Xa : XC G (yf Y) (c a)) (Xb : XC G (yf Y) (c b)) (Xa' : XC G (yf Y) (c a'))
    (Xb' : XC G (yf Y) (c b'))
    (pa : G.Adj (p 1) (c a)) (pa' : G.Adj (p 1) (c a')) (pb : ¬ G.Adj (p 1) (c b))
    (pb' : ¬ G.Adj (p 1) (c b')) (qa : ¬ G.Adj (p 2) (c a)) (qa' : ¬ G.Adj (p 2) (c a'))
    (qb : G.Adj (p 2) (c b)) (qb' : G.Adj (p 2) (c b')) : False := by
  subst hk2
  have h12 : p 1 ≠ p 2 := S.p1k
  have o1 : ∀ t, p 1 ≠ c t := fun t => S.off 1 t le_rfl (by omega)
  have o2 : ∀ t, p 2 ≠ c t := fun t => S.off 2 t (by omega) le_rfl
  have i0 : ∀ (x y : V), (if (0 : ℕ) = 0 then x else y) = x := fun x y => if_pos rfl
  have i1 : ∀ (x y : V), (if (1 : ℕ) = 0 then x else y) = y := fun x y => if_neg one_ne_zero
  refine quad153 (u := p 1) (v := p 2) (g1 := fun t => if t = 0 then c a' else c b')
    (g2 := fun t => if t = 0 then c b else c a) (l1 := 1) (l2 := 1) (e1 := 0) (e2 := 0)
    (f := fun t => p (1 + t)) (L := 1) S.F S.Yne S.Yc (ip_two hab') (ip_two hab.symm)
    (by omega) (by omega) h12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (S.pX le_rfl (by omega))
    (S.pX (by omega) le_rfl) ?_ ?_ (S.pnx le_rfl (by omega)) (S.pnx (by omega) le_rfl) ?_ ?_
    S.hq le_rfl rfl rfl ?_ ?_ (fun t s h0 ht => by omega) (fun t s h0 ht => by omega)
    (fun t s h0 ht => by omega) (fun t s h0 ht => by omega)
  all_goals first
    | (intro t ht; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
        (try simp only [i0, i1]) <;> first
          | exact o1 _ | exact o2 _ | exact S.cX _
          | (simp only [iff_true]; first | exact pa' | exact pa | exact qb | exact qb')
          | (simp only [iff_false]; first | exact pb' | exact pb | exact qa' | exact qa)
          | (simp only [true_or, or_true, iff_true]; first | exact Xa' | exact Xb' | exact Xa | exact Xb)
          | (simp only [Nat.one_ne_zero, zero_ne_one, false_iff, iff_false, not_false_eq_true]
             ; first | exact pb' | exact pb | exact qa' | exact qa)
          | (simp only [iff_true]; first | exact pa' | exact pa | exact qb | exact qb')
          | exact S.pX (by omega) (by omega) | exact S.pnx (by omega) (by omega))
    | (intro s t hs ht
       rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
       rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp only [i0, i1] <;>
       first
        | exact fun h => (hd _ _ (Or.inr rfl) (Or.inl rfl)).1 h.symm
        | exact fun h => (hd _ _ (Or.inr rfl) (Or.inr rfl)).1 h.symm
        | exact fun h => (hd _ _ (Or.inl rfl) (Or.inl rfl)).1 h.symm
        | exact fun h => (hd _ _ (Or.inl rfl) (Or.inr rfl)).1 h.symm
        | exact fun h => (hd _ _ (Or.inr rfl) (Or.inl rfl)).2 h.symm
        | exact fun h => (hd _ _ (Or.inr rfl) (Or.inr rfl)).2 h.symm
        | exact fun h => (hd _ _ (Or.inl rfl) (Or.inl rfl)).2 h.symm
        | exact fun h => (hd _ _ (Or.inl rfl) (Or.inr rfl)).2 h.symm)
end pd
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section c2
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k : ℕ} {α : Bool}
theorem PD.cper (S : PD G Y c n P p k α) (j : ℕ) : c (n + j) = c j := by
  rw [Nat.add_comm]; exact S.hc.per j
theorem PD.cfgO [DecidableEq V] (S : PD G Y c n P p k α) {y1 y2 x2 : ℕ} (h1 : 0 < y1)
    (h12 : y1 < y2) (h2 : y2 < x2) (hx : x2 < n)
    (hQ : ∀ t, t ≤ y1 → (G.Adj (p 1) (c t) ↔ t = 0) ∧ (G.Adj (p k) (c t) ↔ t = y1))
    (hR : ∀ t, y2 ≤ t → t ≤ x2 → (G.Adj (p k) (c t) ↔ t = y2) ∧ (G.Adj (p 1) (c t) ↔ t = x2)) :
    False := by
  have hk := S.k2
  have hn := S.n6
  have hQ' : ∀ s, s ≤ y1 → (G.Adj (p 1) (c (0 + s)) ↔ s = 0) ∧
      (G.Adj (p k) (c (0 + s)) ↔ s = y1) := fun s hs => by rw [Nat.zero_add]; exact hQ s hs
  obtain ⟨Ev1, e1, he1, X1⟩ := S.arcF (a := 0) (L := y1) h1 (by omega) hQ'
  obtain ⟨Ev2, e2, he2, X2⟩ := S.arcR (a := y2) (L := x2 - y2) (by omega) (by omega)
    (fun s hs => by
      have := hR (y2 + s) (by omega) (by omega)
      rw [this.1, this.2]; omega)
  have hc0 : IP G (fun t => c t) y1 := ip_congr (S.fwd 0 y1 (by omega)) (fun t _ => by simp)
  by_cases EB : y1 + 1 = y2
  · by_cases EA : x2 + 1 = n
    · 
      refine long_prism_abd S.F.1.2.1 (fun t => p (1 + t)) (fun t => c t) (fun t => c (x2 - t))
        (k - 1) y1 (x2 - y2) S.hq hc0 (S.bwd (by omega) (by omega)) (by omega) h1 (by omega)
        (by omega) ?_ ?_ ?_
      · intro s t hs ht
        refine ⟨S.off _ _ (by omega) (by omega), ?_⟩
        show G.Adj (p (1 + s)) (c t) ↔ _
        by_cases s0 : s = 0
        · subst s0; rw [Nat.add_zero, (hQ t ht).1]; omega
        by_cases sk : s = k - 1
        · subst sk; rw [show 1 + (k - 1) = k by omega, (hQ t ht).2]; omega
        · rw [iff_false_intro (S.hi _ _ (by omega) (by omega))]; simp only [false_iff]; omega
      · intro s t hs ht
        refine ⟨S.off _ _ (by omega) (by omega), ?_⟩
        show G.Adj (p (1 + s)) (c (x2 - t)) ↔ _
        by_cases s0 : s = 0
        · subst s0; rw [Nat.add_zero, (hR (x2 - t) (by omega) (by omega)).2]; omega
        by_cases sk : s = k - 1
        · subst sk; rw [show 1 + (k - 1) = k by omega, (hR (x2 - t) (by omega) (by omega)).1]
          omega
        · rw [iff_false_intro (S.hi _ _ (by omega) (by omega))]; simp only [false_iff]; omega
      · intro s t hs ht
        refine ⟨fun h => ?_, ?_⟩
        · rw [S.eq0 (by omega) (by omega)] at h; omega
        · show G.Adj (c s) (c (x2 - t)) ↔ _
          rw [S.adj0 (by omega) (by omega)]; omega
    · 
      have hev := apex_even S.B.1 (ip_congr (S.fwd 0 x2 (by omega)) (fun t _ => by simp))
        (by omega) (p 1) (fun t ht => S.off 1 t le_rfl (by omega)) ((hQ 0 (by omega)).1.mpr rfl)
        ((hR x2 (by omega) le_rfl).2.mpr rfl)
        (fun t h0 ht h => by
          rcases (show t ≤ y1 ∨ y2 ≤ t by omega) with h' | h'
          · have := (hQ t h').1.mp h; omega
          · have := (hR t h' (by omega)).2.mp h; omega)
      obtain ⟨r1, hr1⟩ := Ev1
      obtain ⟨r2, hr2⟩ := Ev2
      obtain ⟨r3, hr3⟩ := hev
      omega
  · by_cases EA : x2 + 1 = n
    · 
      have hev := apex_even S.B.1 (S.bwd (b := n + y1) (L := n + y1 - y2) (by omega) (by omega))
        (by omega) (p k) (fun t ht => S.off k _ (by omega) le_rfl)
        (by show G.Adj (p k) (c (n + y1 - 0)); rw [Nat.sub_zero, S.cper]; exact (hQ y1 le_rfl).2.mpr rfl)
        (by
          show G.Adj (p k) (c (n + y1 - (n + y1 - y2)))
          rw [show n + y1 - (n + y1 - y2) = y2 by omega]; exact (hR y2 le_rfl (by omega)).1.mpr rfl)
        (fun t h0 ht h => by
          change G.Adj (p k) (c (n + y1 - t)) at h
          rcases (show t ≤ y1 ∨ y1 < t by omega) with h' | h'
          · rw [show n + y1 - t = n + (y1 - t) by omega, S.cper] at h
            have := (hQ (y1 - t) (by omega)).2.mp h; omega
          · have := (hR (n + y1 - t) (by omega) (by omega)).1.mp h; omega)
      obtain ⟨r1, hr1⟩ := Ev1
      obtain ⟨r2, hr2⟩ := Ev2
      obtain ⟨r3, hr3⟩ := hev
      omega
    · 
      refine quad153 (u := p 1) (v := p k) (g1 := fun t => c t) (g2 := fun t => c (y2 + t))
        (l1 := y1) (l2 := x2 - y2) (e1 := e1) (e2 := e2) (f := fun t => p (1 + t)) (L := k - 1)
        S.F S.Yne S.Yc hc0 (S.fwd y2 (x2 - y2) (by omega)) he1 he2 S.p1k
        (fun t _ => S.off 1 _ le_rfl (by omega)) (fun t _ => S.off 1 _ le_rfl (by omega))
        (fun t _ => S.off k _ (by omega) le_rfl) (fun t _ => S.off k _ (by omega) le_rfl)
        (fun s t hs ht h => by
          change c s = c (y2 + t) at h
          rw [S.eq0 (by omega) (by omega)] at h; omega)
        (fun s t hs ht h => by
          change G.Adj (c s) (c (y2 + t)) at h
          rw [S.adj0 (by omega) (by omega)] at h; omega)
        (fun t ht => (hQ t ht).1)
        (fun t ht => by
          show G.Adj (p 1) (c (y2 + t)) ↔ _
          rw [(hR (y2 + t) (by omega) (by omega)).2]; omega)
        (fun t ht => (hQ t ht).2)
        (fun t ht => by
          show G.Adj (p k) (c (y2 + t)) ↔ _
          rw [(hR (y2 + t) (by omega) (by omega)).1]; omega)
        (S.pX le_rfl (by omega)) (S.pX (by omega) le_rfl) (fun t _ => S.cX _) (fun t _ => S.cX _)
        (S.pnx le_rfl (by omega)) (S.pnx (by omega) le_rfl)
        (fun t ht => by have := X1 t ht; rwa [Nat.zero_add] at this) X2
        S.hq (by omega) (by simp) (by show p (1 + (k - 1)) = p k; rw [show 1 + (k - 1) = k by omega])
        (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega))
        (fun t s h0 ht hs => S.off _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.off _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.hi _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.hi _ _ (by omega) (by omega))
end c2
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section c3
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k : ℕ} {α : Bool}
theorem PD.pair153 [DecidableEq V] (S : PD G Y c n P p k α) (hk2 : k = 2)
    (hcomp : ∀ t, XC G (yf Y) (c t) →
      (G.Adj (p 1) (c t) ↔ P t = α) ∧ (G.Adj (p 2) (c t) ↔ P t ≠ α))
    {u w : ℕ} (hu : u + 1 ≤ n) (hw : w + 1 ≤ n)
    (Xu : XC G (yf Y) (c u)) (Xu1 : XC G (yf Y) (c (u + 1)))
    (Xw : XC G (yf Y) (c w)) (Xw1 : XC G (yf Y) (c (w + 1)))
    (hsep : ∀ x y, (x = u ∨ x = u + 1) → (y = w ∨ y = w + 1) →
      c x ≠ c y ∧ ¬ G.Adj (c x) (c y)) : False := by
  have fu := S.flip_c Xu Xu1
  have fw := S.flip_c Xw Xw1
  have adjr : ∀ x, x + 1 ≤ n → G.Adj (c x) (c (x + 1)) := fun x hx => by
    rw [S.adj0 (by omega) (by omega)]; omega
  obtain ⟨a, b, hab, Xa, Xb, Pa, Pb⟩ : ∃ a b, ((a = u ∧ b = u + 1) ∨ (a = u + 1 ∧ b = u)) ∧
      XC G (yf Y) (c a) ∧ XC G (yf Y) (c b) ∧ P a = α ∧ P b ≠ α := by
    by_cases h : P u = α
    · exact ⟨u, u + 1, Or.inl ⟨rfl, rfl⟩, Xu, Xu1, h, fun h' => fu (h'.trans h.symm)⟩
    · refine ⟨u + 1, u, Or.inr ⟨rfl, rfl⟩, Xu1, Xu, ?_, h⟩
      revert fu h; cases P (u + 1) <;> cases P u <;> cases α <;> simp
  obtain ⟨a', b', hab', Xa', Xb', Pa', Pb'⟩ : ∃ a b, ((a = w ∧ b = w + 1) ∨ (a = w + 1 ∧ b = w)) ∧
      XC G (yf Y) (c a) ∧ XC G (yf Y) (c b) ∧ P a = α ∧ P b ≠ α := by
    by_cases h : P w = α
    · exact ⟨w, w + 1, Or.inl ⟨rfl, rfl⟩, Xw, Xw1, h, fun h' => fw (h'.trans h.symm)⟩
    · refine ⟨w + 1, w, Or.inr ⟨rfl, rfl⟩, Xw1, Xw, ?_, h⟩
      revert fw h; cases P (w + 1) <;> cases P w <;> cases α <;> simp
  have hA2 : G.Adj (c a) (c b) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact adjr _ hu
    · exact (adjr _ hu).symm
  have hA2' : G.Adj (c a') (c b') := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact adjr _ hw
    · exact (adjr _ hw).symm
  refine S.six153 hk2 hA2 hA2' (fun x y hx hy => hsep x y (by omega) (by omega)) Xa Xb Xa' Xb'
    ((hcomp a Xa).1.mpr Pa) ((hcomp a' Xa').1.mpr Pa') (fun h => Pb ((hcomp b Xb).1.mp h))
    (fun h => Pb' ((hcomp b' Xb').1.mp h)) (fun h => (hcomp a Xa).2.mp h Pa)
    (fun h => (hcomp a' Xa').2.mp h Pa') ((hcomp b Xb).2.mpr Pb) ((hcomp b' Xb').2.mpr Pb')
theorem PD.cfgS1 [DecidableEq V] (S : PD G Y c n P p k α) {y1 x2 y2 : ℕ} (h1 : 0 < y1)
    (h12 : y1 < x2) (h2 : x2 < y2) (hy : y2 < n) (E1 : y1 + 1 = x2) (E2 : y2 + 1 < n)
    (hQ : ∀ t, t ≤ y1 → (G.Adj (p 1) (c t) ↔ t = 0) ∧ (G.Adj (p k) (c t) ↔ t = y1))
    (hQ' : ∀ t, x2 ≤ t → t ≤ y2 → (G.Adj (p 1) (c t) ↔ t = x2) ∧ (G.Adj (p k) (c t) ↔ t = y2)) :
    False := by
  have hk := S.k2
  have hn := S.n6
  obtain ⟨Ev1, e1, he1, X1⟩ := S.arcF (a := 0) (L := y1) h1 (by omega)
    (fun s hs => by rw [Nat.zero_add]; exact hQ s hs)
  obtain ⟨Ev2, e2, he2, X2⟩ := S.arcF (a := x2) (L := y2 - x2) (by omega) (by omega)
    (fun s hs => by
      have := hQ' (x2 + s) (by omega) (by omega)
      rw [this.1, this.2]; omega)
  have XA : ∀ t, t ≤ y1 → (XC G (yf Y) (c t) ↔ (t = e1 ∨ t = e1 + 1)) := fun t ht => by
    have := X1 t ht; rwa [Nat.zero_add] at this
  have XB : ∀ t, x2 ≤ t → t ≤ y2 → (XC G (yf Y) (c t) ↔ (t = x2 + e2 ∨ t = x2 + e2 + 1)) :=
    fun t h h' => by
      have := X2 (t - x2) (by omega)
      rw [show x2 + (t - x2) = t by omega] at this; rw [this]; omega
  have Py1 : P y1 ≠ α := S.hB y1 ((hQ y1 le_rfl).2.mpr rfl)
  have Px2 : P x2 = α := S.hA x2 ((hQ' x2 le_rfl (by omega)).1.mpr rfl)
  obtain ⟨Cy1, Cx2⟩ := S.opp_c (t := y1) (by rw [E1, Px2]; exact fun h => Py1 h.symm)
  rw [E1] at Cx2
  have he1' : e1 + 1 = y1 := by have := (XA y1 le_rfl).mp Cy1; omega
  have he2' : e2 = 0 := by have := (XB x2 le_rfl (by omega)).mp Cx2; omega
  have hev := apex_even S.B.1 (S.fwd y1 (y2 - y1) (by omega)) (by omega) (p k)
    (fun t ht => S.off k _ (by omega) le_rfl)
    (by show G.Adj (p k) (c (y1 + 0)); rw [Nat.add_zero]; exact (hQ y1 le_rfl).2.mpr rfl)
    (by
      show G.Adj (p k) (c (y1 + (y2 - y1))); rw [show y1 + (y2 - y1) = y2 by omega]
      exact (hQ' y2 (by omega) le_rfl).2.mpr rfl)
    (fun t h0 ht h => by
      have := (hQ' (y1 + t) (by omega) (by omega)).2.mp h; omega)
  set la := y1 - 1 with hla
  set lb := k - 1 with hlb
  set ld := y2 - x2 - 1 with hld
  have hP := ip_app3 (S.bwd (b := y1 - 1) (L := la) (by omega) (by omega)) S.hq
    (S.bwd (b := y2) (L := ld) (by omega) (by omega))
    (fun i j hi hj => (S.off _ _ (by omega) (by omega)).symm)
    (fun i j hi hj h => by
      change G.Adj (c (y1 - 1 - i)) (p (1 + j)) at h
      by_cases j0 : j = 0
      · subst j0
        have := (hQ (y1 - 1 - i) (by omega)).1.mp (by rw [Nat.add_zero] at h; exact h.symm)
        omega
      by_cases jk : j = k - 1
      · subst jk
        rw [show 1 + (k - 1) = k by omega] at h
        have := (hQ (y1 - 1 - i) (by omega)).2.mp h.symm; omega
      · exact absurd h.symm (S.hi _ _ (by omega) (by omega)))
    (by
      show G.Adj (c (y1 - 1 - la)) (p (1 + 0))
      rw [show y1 - 1 - la = 0 by omega, Nat.add_zero]; exact ((hQ 0 (by omega)).1.mpr rfl).symm)
    (fun i j hi hj h => by
      change c (y1 - 1 - i) = c (y2 - j) at h
      rw [S.eq0 (by omega) (by omega)] at h; omega)
    (fun i j hi hj h => by
      change G.Adj (c (y1 - 1 - i)) (c (y2 - j)) at h
      rw [S.adj0 (by omega) (by omega)] at h; omega)
    (fun i j hi hj => S.off _ _ (by omega) (by omega))
    (fun i j hi hj h => by
      change G.Adj (p (1 + i)) (c (y2 - j)) at h
      by_cases i0 : i = 0
      · subst i0
        have := (hQ' (y2 - j) (by omega) (by omega)).1.mp (by rw [Nat.add_zero] at h; exact h)
        omega
      by_cases ik : i = k - 1
      · subst ik
        rw [show 1 + (k - 1) = k by omega] at h
        have := (hQ' (y2 - j) (by omega) (by omega)).2.mp h; omega
      · exact absurd h (S.hi _ _ (by omega) (by omega)))
    (by
      show G.Adj (p (1 + lb)) (c (y2 - 0))
      rw [show 1 + lb = k by omega, Nat.sub_zero]; exact (hQ' y2 (by omega) le_rfl).2.mpr rfl)
  set q := app (app (fun t => c (y1 - 1 - t)) la (fun t => p (1 + t))) (la + lb + 1)
    (fun t => c (y2 - t)) with hqdef
  have qA : ∀ t, t ≤ la → q t = c (y1 - 1 - t) := fun t h => by
    rw [hqdef]; unfold app; rw [if_pos (by omega), if_pos h]
  have qB : ∀ t, la < t → t ≤ la + lb + 1 → q t = p (1 + (t - la - 1)) := fun t h h' => by
    rw [hqdef]; unfold app; rw [if_pos h', if_neg (by omega)]
  have qD : ∀ t, la + lb + 1 < t → q t = c (y2 - (t - (la + lb + 1) - 1)) := fun t h => by
    rw [hqdef]; unfold app; rw [if_neg (by omega)]
  have qX : ∀ t, t ≤ la + lb + 1 + ld + 1 → q t ∉ yf Y := by
    intro t ht
    rcases (show t ≤ la ∨ (la < t ∧ t ≤ la + lb + 1) ∨ la + lb + 1 < t by omega) with
      h | ⟨h, h'⟩ | h
    · rw [qA t h]; exact S.cX _
    · rw [qB t h h']; exact S.pX (by omega) (by omega)
    · rw [qD t h]; exact S.cX _
  have q0 : XC G (yf Y) (q 0) := by
    rw [qA 0 (by omega), Nat.sub_zero, XA _ (by omega)]; omega
  have ql : XC G (yf Y) (q (la + lb + 1 + ld + 1)) := by
    rw [qD _ (by omega), XB _ (by omega) (by omega)]; omega
  have qint : ∀ t, 0 < t → t < la + lb + 1 + ld + 1 → ¬ XC G (yf Y) (q t) := by
    intro t h0 ht
    rcases (show t ≤ la ∨ (la < t ∧ t ≤ la + lb + 1) ∨ la + lb + 1 < t by omega) with
      h | ⟨h, h'⟩ | h
    · rw [qA t h, XA _ (by omega)]; omega
    · rw [qB t h h']; exact S.pnx (by omega) (by omega)
    · rw [qD t h, XB _ (by omega) (by omega)]; omega
  have hodd : Odd (la + lb + 1 + ld + 1) := by
    obtain ⟨r1, hr1⟩ := Ev1
    obtain ⟨r2, hr2⟩ := Ev2
    obtain ⟨r3, hr3⟩ := hev
    exact ⟨(la + lb + 1 + ld) / 2, by omega⟩
  have h3 := S.len3 hP (by omega) hodd qX q0 ql qint
  have hk2 : k = 2 := by omega
  have hy1 : y1 = 1 := by omega
  have hy2 : y2 = x2 + 1 := by omega
  have hcomp : ∀ t, XC G (yf Y) (c t) →
      (G.Adj (p 1) (c t) ↔ P t = α) ∧ (G.Adj (p 2) (c t) ↔ P t ≠ α) := by
    intro t hX
    obtain ⟨j, hj0, hj3, hadj⟩ := S.path_adj hP (by omega) hodd qX q0 ql qint hX
    have hq1 : q 1 = p 1 := by rw [qB 1 (by omega) (by omega)]; congr 1; omega
    have hq2 : q 2 = p 2 := by rw [qB 2 (by omega) (by omega)]; congr 1; omega
    have hB2 : ∀ t, G.Adj (p 2) (c t) → P t ≠ α := fun t h => S.hB t (by rw [hk2]; exact h)
    have key : G.Adj (p 1) (c t) ∨ G.Adj (p 2) (c t) := by
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · rw [hq1] at hadj; exact Or.inl hadj.symm
      · rw [hq2] at hadj; exact Or.inr hadj.symm
    constructor
    · constructor
      · exact S.hA t
      · intro hP'; rcases key with h | h
        · exact h
        · exact absurd hP' (hB2 t h)
    · constructor
      · exact hB2 t
      · intro hP'; rcases key with h | h
        · exact absurd (S.hA t h) hP'
        · exact h
  have P0 : P 0 = α := S.hA 0 ((hQ 0 (by omega)).1.mpr rfl)
  have P3 : P y2 ≠ α := S.hB y2 ((hQ' y2 (by omega) le_rfl).2.mpr rfl)
  obtain ⟨e, he3, hen, Xe, Xe1⟩ := S.exists_edge (a := y2) (b := n) (by omega)
    (by rw [S.Pn, P0]; exact fun h => P3 h.symm)
  have C0 : XC G (yf Y) (c 0) := (XA 0 (by omega)).mpr (Or.inl (by omega))
  have C1 : XC G (yf Y) (c 1) := (XA 1 (by omega)).mpr (Or.inr (by omega))
  have C2 : XC G (yf Y) (c 2) := (XB 2 (by omega) (by omega)).mpr (Or.inl (by omega))
  have C3 : XC G (yf Y) (c 3) := (XB 3 (by omega) (by omega)).mpr (Or.inr (by omega))
  have sep : ∀ u w, u + 1 ≤ n → w + 1 ≤ n → u + 3 ≤ w → w + 3 ≤ u + n →
      ∀ x y, (x = u ∨ x = u + 1) → (y = w ∨ y = w + 1) → c x ≠ c y ∧ ¬ G.Adj (c x) (c y) := by
    intro u w hu hw h1' h2' x y hx hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [S.eq0 (by omega) (by omega)] at h; omega
    · rw [S.adj0 (by omega) (by omega)] at h; omega
  rcases (show e = 3 ∨ e + 1 = n ∨ (4 ≤ e ∧ e + 3 ≤ n) ∨ (e + 2 = n ∧ 7 ≤ n) ∨
      (e = 4 ∧ n = 6) by omega) with h | h | h | h | h
  · subst h
    exact S.pair153 hk2 hcomp (u := 0) (w := 3) (by omega) (by omega) C0 C1 C3 Xe1
      (sep 0 3 (by omega) (by omega) (by omega) (by omega))
  · have Cn : XC G (yf Y) (c (e + 1)) := Xe1
    exact S.pair153 hk2 hcomp (u := 2) (w := e) (by omega) (by omega) C2 C3 Xe Xe1
      (sep 2 e (by omega) (by omega) (by omega) (by omega))
  · exact S.pair153 hk2 hcomp (u := 0) (w := e) (by omega) (by omega) C0 C1 Xe Xe1
      (sep 0 e (by omega) (by omega) (by omega) (by omega))
  · exact S.pair153 hk2 hcomp (u := 2) (w := e) (by omega) (by omega) C2 C3 Xe Xe1
      (sep 2 e (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨rfl, rfl⟩ := h
    exact S.pair153 hk2 hcomp (u := 0) (w := 3) (by omega) (by omega) C0 C1 C3 Xe
      (sep 0 3 (by omega) (by omega) (by omega) (by omega))
end c3
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section c4
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k : ℕ} {α : Bool}
theorem PD.cfgS [DecidableEq V] (S : PD G Y c n P p k α) {y1 x2 y2 : ℕ} (h1 : 0 < y1)
    (h12 : y1 < x2) (h2 : x2 < y2) (hy : y2 < n)
    (hQ : ∀ t, t ≤ y1 → (G.Adj (p 1) (c t) ↔ t = 0) ∧ (G.Adj (p k) (c t) ↔ t = y1))
    (hQ' : ∀ t, x2 ≤ t → t ≤ y2 → (G.Adj (p 1) (c t) ↔ t = x2) ∧ (G.Adj (p k) (c t) ↔ t = y2)) :
    False := by
  have hk := S.k2
  have hn := S.n6
  by_cases E1 : y1 + 1 = x2
  · by_cases E2 : y2 + 1 = n
    · obtain ⟨Ev1, e1, he1, X1⟩ := S.arcF (a := 0) (L := y1) h1 (by omega)
        (fun s hs => by rw [Nat.zero_add]; exact hQ s hs)
      obtain ⟨Ev2, e2, he2, X2⟩ := S.arcF (a := x2) (L := y2 - x2) (by omega) (by omega)
        (fun s hs => by
          have := hQ' (x2 + s) (by omega) (by omega)
          rw [this.1, this.2]; omega)
      have Py1 : P y1 ≠ α := S.hB y1 ((hQ y1 le_rfl).2.mpr rfl)
      have Px2 : P x2 = α := S.hA x2 ((hQ' x2 le_rfl (by omega)).1.mpr rfl)
      have Py2 : P y2 ≠ α := S.hB y2 ((hQ' y2 (by omega) le_rfl).2.mpr rfl)
      have P0 : P 0 = α := S.hA 0 ((hQ 0 (by omega)).1.mpr rfl)
      obtain ⟨Cy1, -⟩ := S.opp_c (t := y1) (by rw [E1, Px2]; exact fun h => Py1 h.symm)
      obtain ⟨Cy2, Cn⟩ := S.opp_c (t := y2) (by rw [E2, S.Pn, P0]; exact fun h => Py2 h.symm)
      rw [E2, S.cn] at Cn
      have Cx2 : XC G (yf Y) (c x2) := by
        have := S.opp_c (t := y1) (by rw [E1, Px2]; exact fun h => Py1 h.symm)
        rw [E1] at this; exact this.2
      have a1 := (X1 0 (by omega)).mp (by simpa using Cn)
      have a2 := (X1 y1 le_rfl).mp (by simpa using Cy1)
      have a3 := (X2 0 (by omega)).mp (by simpa using Cx2)
      have a4 := (X2 (y2 - x2) le_rfl).mp (by rw [show x2 + (y2 - x2) = y2 by omega]; exact Cy2)
      omega
    · exact S.cfgS1 h1 h12 h2 hy E1 (by omega) hQ hQ'
  · by_cases E2 : y2 + 1 = n
    · 
      refine (S.shift x2).cfgS1 (y1 := y2 - x2) (x2 := n - x2) (y2 := n - x2 + y1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · intro t ht
        show (G.Adj (p 1) (c (x2 + t)) ↔ _) ∧ (G.Adj (p k) (c (x2 + t)) ↔ _)
        rw [(hQ' (x2 + t) (by omega) (by omega)).1, (hQ' (x2 + t) (by omega) (by omega)).2]
        omega
      · intro t h h'
        show (G.Adj (p 1) (c (x2 + t)) ↔ _) ∧ (G.Adj (p k) (c (x2 + t)) ↔ _)
        rw [show x2 + t = n + (t - (n - x2)) by omega, S.cper, (hQ _ (by omega)).1,
          (hQ _ (by omega)).2]
        omega
    · obtain ⟨Ev1, e1, he1, X1⟩ := S.arcF (a := 0) (L := y1) h1 (by omega)
        (fun s hs => by rw [Nat.zero_add]; exact hQ s hs)
      obtain ⟨Ev2, e2, he2, X2⟩ := S.arcF (a := x2) (L := y2 - x2) (by omega) (by omega)
        (fun s hs => by
          have := hQ' (x2 + s) (by omega) (by omega)
          rw [this.1, this.2]; omega)
      refine quad153 (u := p 1) (v := p k) (g1 := fun t => c t) (g2 := fun t => c (y2 - t))
        (l1 := y1) (l2 := y2 - x2) (e1 := e1) (e2 := y2 - x2 - e2 - 1) (f := fun t => p (1 + t))
        (L := k - 1) S.F S.Yne S.Yc (ip_congr (S.fwd 0 y1 (by omega)) (fun t _ => by simp))
        (S.bwd (by omega) (by omega)) he1 (by omega) S.p1k
        (fun t _ => S.off 1 _ le_rfl (by omega)) (fun t _ => S.off 1 _ le_rfl (by omega))
        (fun t _ => S.off k _ (by omega) le_rfl) (fun t _ => S.off k _ (by omega) le_rfl)
        (fun s t hs ht h => by
          change c s = c (y2 - t) at h
          rw [S.eq0 (by omega) (by omega)] at h; omega)
        (fun s t hs ht h => by
          change G.Adj (c s) (c (y2 - t)) at h
          rw [S.adj0 (by omega) (by omega)] at h; omega)
        (fun t ht => (hQ t ht).1)
        (fun t ht => by
          show G.Adj (p 1) (c (y2 - t)) ↔ _
          rw [(hQ' (y2 - t) (by omega) (by omega)).1]; omega)
        (fun t ht => (hQ t ht).2)
        (fun t ht => by
          show G.Adj (p k) (c (y2 - t)) ↔ _
          rw [(hQ' (y2 - t) (by omega) (by omega)).2]; omega)
        (S.pX le_rfl (by omega)) (S.pX (by omega) le_rfl) (fun t _ => S.cX _) (fun t _ => S.cX _)
        (S.pnx le_rfl (by omega)) (S.pnx (by omega) le_rfl)
        (fun t ht => by have := X1 t ht; rwa [Nat.zero_add] at this)
        (fun t ht => by
          show XC G (yf Y) (c (y2 - t)) ↔ _
          have := X2 (y2 - t - x2) (by omega)
          rw [show x2 + (y2 - t - x2) = y2 - t by omega] at this
          rw [this]; omega)
        S.hq (by omega) (by simp) (by show p (1 + (k - 1)) = p k; rw [show 1 + (k - 1) = k by omega])
        (fun t ht => S.pX (by omega) (by omega)) (fun t ht => S.pnx (by omega) (by omega))
        (fun t s h0 ht hs => S.off _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.off _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.hi _ _ (by omega) (by omega))
        (fun t s h0 ht hs => S.hi _ _ (by omega) (by omega))
end c4
section c4s
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Std.toPD (S : Std G Y c n P p k m)
    (hA1 : ∀ t, G.Adj (p 1) (c t) → P t = P 0)
    (hA2 : ∀ t, G.Adj (p k) (c t) → P t = P m)
    (hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t)) : PD G Y c n P p k (P 0) :=
  { S.toRim with
    hq := S.p_seg (i := 1) (j := k) (by have := S.k2; omega) (by omega), k2 := S.k2,
    off := S.off, pY := S.pY, pnc := S.pnc, hi := hi, hA := hA1,
    hB := fun t h => by rw [hA2 t h]; exact S.par }
theorem Std.claim4 [DecidableEq V] (S : Std G Y c n P p k m)
    (hA1 : ∀ t, G.Adj (p 1) (c t) → P t = P 0)
    (hA2 : ∀ t, G.Adj (p k) (c t) → P t = P m)
    (hi : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t)) :
    (∀ t, G.Adj (p 1) (c t) → c t = c 0) ∨ (∀ t, G.Adj (p k) (c t) → c t = c m) := by
  have T := S.toPD hA1 hA2 hi
  have hk := S.k2
  have hn := S.n6
  have hm2 := S.m2
  have hmn := S.mn
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t1, ht1, ne1⟩, ⟨t2, ht2, ne2⟩⟩ := hcon
  obtain ⟨u1, hu1, eu1, -⟩ := S.c_idx t1
  obtain ⟨u2, hu2, eu2, -⟩ := S.c_idx t2
  rw [← eu1] at ht1 ne1
  rw [← eu2] at ht2 ne2
  have hu1p : 1 ≤ u1 := by
    by_contra h; exact ne1 (by rw [show u1 = 0 by omega])
  have hu2m : u2 ≠ m := fun h => ne2 (by rw [h])
  have noAB : ∀ t, G.Adj (p 1) (c t) → G.Adj (p k) (c t) → False := fun t h h' =>
    T.hB t h' (T.hA t h)
  have A0 : G.Adj (p 1) (c 0) := S.adj_10
  have An : G.Adj (p 1) (c n) := by rw [S.cn]; exact A0
  have Bm : G.Adj (p k) (c m) := S.adj_km
  obtain ⟨β1, hb1, hb1n, Bb1, b1min⟩ := exists_min (P := fun t => G.Adj (p k) (c t)) (i := 1)
    (j := n) ⟨m, by omega, by omega, Bm⟩
  have hb1m : β1 ≤ m := by by_contra h; exact b1min m (by omega) (by omega) Bm
  obtain ⟨α1, ha1, ha1b, Aa1, a1max⟩ := exists_max (P := fun t => G.Adj (p 1) (c t)) (i := 0)
    (j := β1) ⟨0, le_rfl, by omega, A0⟩
  have ha1b' : α1 < β1 := by
    rcases Nat.lt_or_ge α1 β1 with h | h
    · exact h
    · exact absurd Bb1 (fun hB => noAB β1 (by rw [show β1 = α1 by omega]; exact Aa1) hB)
  obtain ⟨α2, ha2, ha2n, Aa2, a2min⟩ := exists_min (P := fun t => G.Adj (p 1) (c t)) (i := β1)
    (j := n) ⟨n, by omega, le_rfl, An⟩
  have ha2b : β1 < α2 := by
    rcases Nat.lt_or_ge β1 α2 with h | h
    · exact h
    · exact absurd Bb1 (fun hB => noAB β1 (by rw [show β1 = α2 by omega]; exact Aa2) hB)
  obtain ⟨β2, hb2, hb2a, Bb2, b2max⟩ := exists_max (P := fun t => G.Adj (p k) (c t)) (i := β1)
    (j := α2) ⟨β1, le_rfl, by omega, Bb1⟩
  have hb2a' : β2 < α2 := by
    rcases Nat.lt_or_ge β2 α2 with h | h
    · exact h
    · exact absurd Bb2 (fun hB => noAB β2 (by rw [show β2 = α2 by omega]; exact Aa2) hB)
  have B0 : ¬ G.Adj (p k) (c 0) := fun h => noAB 0 A0 h
  have hQ : ∀ t, t ≤ β1 - α1 → (G.Adj (p 1) ((fun t => c (α1 + t)) t) ↔ t = 0) ∧
      (G.Adj (p k) ((fun t => c (α1 + t)) t) ↔ t = β1 - α1) := by
    intro t ht
    show (G.Adj (p 1) (c (α1 + t)) ↔ _) ∧ (G.Adj (p k) (c (α1 + t)) ↔ _)
    constructor
    · refine ⟨fun h => ?_, fun h => by rw [h, Nat.add_zero]; exact Aa1⟩
      by_contra h0; exact a1max (α1 + t) (by omega) (by omega) h
    · refine ⟨fun h => ?_, fun h => by rw [h, show α1 + (β1 - α1) = β1 by omega]; exact Bb1⟩
      by_contra h0
      rcases Nat.eq_zero_or_pos (α1 + t) with h' | h'
      · rw [h'] at h; exact B0 h
      · exact b1min (α1 + t) h' (by omega) h
  rcases Nat.lt_or_ge β1 β2 with hlt | hge
  · 
    have hwrap : ¬ (α1 = 0 ∧ α2 = n) := by
      rintro ⟨h0, hn'⟩
      rcases (show u1 ≤ β1 ∨ β1 < u1 by omega) with h | h
      · exact a1max u1 (by omega) h ht1
      · exact a2min u1 (by omega) (by omega) ht1
    refine (T.shift α1).cfgO (y1 := β1 - α1) (y2 := β2 - α1) (x2 := α2 - α1) (by omega)
      (by omega) (by omega) (by omega) hQ ?_
    intro t h h'
    show (G.Adj (p k) (c (α1 + t)) ↔ _) ∧ (G.Adj (p 1) (c (α1 + t)) ↔ _)
    constructor
    · refine ⟨fun hB => ?_, fun he => by rw [he, show α1 + (β2 - α1) = β2 by omega]; exact Bb2⟩
      by_contra hne; exact b2max (α1 + t) (by omega) (by omega) hB
    · refine ⟨fun hA => ?_, fun he => by rw [he, show α1 + (α2 - α1) = α2 by omega]; exact Aa2⟩
      by_contra hne; exact a2min (α1 + t) (by omega) (by omega) hA
  · 
    have hb12 : β2 = β1 := by omega
    obtain ⟨t3, ht3a, ht3n, Bt3⟩ : ∃ t, α2 < t ∧ t < n ∧ G.Adj (p k) (c t) := by
      by_contra hno
      push Not at hno
      apply hu2m
      have e1 : u2 = β1 := by
        rcases Nat.eq_zero_or_pos u2 with h0 | h0
        · rw [h0] at ht2; exact absurd ht2 B0
        by_contra hne
        rcases (show u2 < β1 ∨ (β1 < u2 ∧ u2 ≤ α2) ∨ α2 < u2 by omega) with h | h | h
        · exact b1min u2 h0 h ht2
        · exact b2max u2 (by omega) h.2 ht2
        · exact hno u2 h hu2 ht2
      have e2 : m = β1 := by
        by_contra hne
        rcases (show m < β1 ∨ (β1 < m ∧ m ≤ α2) ∨ α2 < m by omega) with h | h | h
        · exact b1min m (by omega) h Bm
        · exact b2max m (by omega) h.2 Bm
        · exact hno m h (by omega) Bm
      omega
    obtain ⟨β3, hb3, hb3n, Bb3, b3min⟩ := exists_min (P := fun t => G.Adj (p k) (c t)) (i := α2)
      (j := n) ⟨t3, by omega, by omega, Bt3⟩
    have hb3a : α2 < β3 := by
      rcases Nat.lt_or_ge α2 β3 with h | h
      · exact h
      · exact absurd Bb3 (fun hB => noAB β3 (by rw [show β3 = α2 by omega]; exact Aa2) hB)
    have hb3n' : β3 < n := by
      rcases Nat.lt_or_ge β3 n with h | h
      · exact h
      · exact absurd Bb3 (fun hB => noAB β3 (by rw [show β3 = n by omega]; exact An) hB)
    obtain ⟨α3, ha3, ha3b, Aa3, a3max⟩ := exists_max (P := fun t => G.Adj (p 1) (c t)) (i := α2)
      (j := β3) ⟨α2, le_rfl, by omega, Aa2⟩
    have ha3b' : α3 < β3 := by
      rcases Nat.lt_or_ge α3 β3 with h | h
      · exact h
      · exact absurd Bb3 (fun hB => noAB β3 (by rw [show β3 = α3 by omega]; exact Aa3) hB)
    refine (T.shift α1).cfgS (y1 := β1 - α1) (x2 := α3 - α1) (y2 := β3 - α1) (by omega)
      (by omega) (by omega) (by omega) hQ ?_
    intro t h h'
    show (G.Adj (p 1) (c (α1 + t)) ↔ _) ∧ (G.Adj (p k) (c (α1 + t)) ↔ _)
    constructor
    · refine ⟨fun hA => ?_, fun he => by rw [he, show α1 + (α3 - α1) = α3 by omega]; exact Aa3⟩
      by_contra hne; exact a3max (α1 + t) (by omega) (by omega) hA
    · refine ⟨fun hB => ?_, fun he => by rw [he, show α1 + (β3 - α1) = β3 by omega]; exact Bb3⟩
      by_contra hne; exact b3min (α1 + t) (by omega) (by omega) hB
end c4s
section c4l
variable [Fintype V] [DecidableEq V]
theorem claim4_list (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (f1 fk : V) (hf1 : fs.head? = some f1) (hfk : fs.getLast? = some fk)
    (hA1 : ∀ u ∈ cl, G.Adj f1 u → SameWheelParity G cl Y u x1)
    (hA2 : ∀ u ∈ cl, G.Adj fk u → SameWheelParity G cl Y u x2)
    (hint : ∀ i f, 1 ≤ i → i + 1 < fs.length → fs[i]? = some f → ∀ u ∈ cl, ¬ G.Adj f u) :
    (∀ u ∈ cl, G.Adj f1 u → u = x1) ∨ (∀ u ∈ cl, G.Adj fk u → u = x2) := by
  obtain ⟨c, n, P, p, m, S, hmem, hcl, hsw, hfs, -, -, hpf, hc0, hcm⟩ :=
    bridge16c G hG cl Y hW x1 x2 fs hx1 hx2 hx12 hpar hP hk hfC hfY hfn
  have ef1 : p 1 = f1 := by
    have h := hpf 0 (by omega)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hf1
    rw [h, hf1]
  have efk : p fs.length = fk := by
    have h := hpf (fs.length - 1) (by omega)
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hfk
    rw [show fs.length - 1 + 1 = fs.length by omega] at h
    rw [h, hfk]
  have H := S.claim4 (fun t h => ?_) (fun t h => ?_) (fun i t h1 h2 h => ?_)
  · rcases H with H | H
    · left
      intro u hu h
      obtain ⟨t, -, rfl⟩ := (hmem u).mp hu
      rw [← ef1] at h; rw [H t h, hc0]
    · right
      intro u hu h
      obtain ⟨t, -, rfl⟩ := (hmem u).mp hu
      rw [← efk] at h; rw [H t h, hcm]
  · rw [ef1] at h
    have := hA1 _ (hcl t) h
    rw [← hc0] at this
    exact (hsw t 0).mp this
  · rw [efk] at h
    have := hA2 _ (hcl t) h
    rw [← hcm] at this
    exact (hsw t m).mp this
  · have e := hpf (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at e
    exact hint (i - 1) (p i) (by omega) (by omega)
      (by rw [e, List.getElem?_eq_getElem]) (c t) (hcl t) h
end c4l
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : SPGT.S16.IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SPGT.S16.SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (f1 fk : V) (hf1 : fs.head? = some f1) (hfk : fs.getLast? = some fk)
    (hA1 : ∀ u ∈ cl, G.Adj f1 u → SPGT.S16.SameWheelParity G cl Y u x1)
    (hA2 : ∀ u ∈ cl, G.Adj fk u → SPGT.S16.SameWheelParity G cl Y u x2)
    (hint : ∀ i f, 1 ≤ i → i + 1 < fs.length → fs[i]? = some f → ∀ u ∈ cl, ¬ G.Adj f u) :
    (∀ u ∈ cl, G.Adj f1 u → u = x1) ∨ (∀ u ∈ cl, G.Adj fk u → u = x2) :=
  SPGT.S16.L.claim4_list G hG cl Y hW x1 x2 fs hx1 hx2 hx12 hpar hP hk hfC hfY hfn f1 fk hf1 hfk
    hA1 hA2 hint
