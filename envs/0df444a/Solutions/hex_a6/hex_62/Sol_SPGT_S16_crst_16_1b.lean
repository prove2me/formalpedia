-- Prove2me | solution 1 for SPGT.S16.crst_16_1b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:33.708862+00:00
-- url     : https://prove2.me/submissions/ca32ab25-5108-4e72-ba83-22c10771ea90

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_d8.hex_58.Thm_SPGT_S16_crst_16_1_claim1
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
namespace SPGT.S16D
open StrongPerfectGraph.Main SPGT SPGT.RR SPGT.S16 SPGT.S16.L
def Ech (S : ℕ → Prop) (P : ℕ → ℕ) (t : ℕ) : Prop := S t ∧ S (t + 1) ∧ P t ≠ P (t + 1)
section core
variable {n : ℕ} {S : ℕ → Prop} {P : ℕ → ℕ}
theorem chg_of_claim (hC : ∀ x d, 1 ≤ d → d + 2 ≤ n → S x → S (x + d) → P x ≠ P (x + d) →
      d = 1 ∨ ∃ t, 0 < t ∧ t < d ∧ S (x + t)) :
    ∀ d x, 1 ≤ d → d + 2 ≤ n → S x → S (x + d) → P x ≠ P (x + d) →
      ∃ t, t < d ∧ Ech S P (x + t) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x h1 h2 hx hy hp
    rcases hC x d h1 h2 hx hy hp with rfl | ⟨t, ht0, htd, hst⟩
    · exact ⟨0, by omega, hx, hy, hp⟩
    · by_cases hpt : P x = P (x + t)
      · obtain ⟨s, hs, he⟩ := ih (d - t) (by omega) (x + t) (by omega) (by omega) hst
          (by rw [show x + t + (d - t) = x + d by omega]; exact hy)
          (by rw [show x + t + (d - t) = x + d by omega, ← hpt]; exact hp)
        exact ⟨t + s, by omega, by rw [show x + (t + s) = x + t + s by omega]; exact he⟩
      · obtain ⟨s, hs, he⟩ := ih t htd x ht0 (by omega) hx hst hpt
        exact ⟨s, by omega, he⟩
theorem core (hn : 6 ≤ n) (hSp : ∀ t, S (t + n) ↔ S t) (hPp : ∀ t, P (t + n) = P t)
    (hP2 : ∀ t, P t < 2)
    (hF : ∀ d x, 1 ≤ d → d + 2 ≤ n → S x → S (x + d) → P x ≠ P (x + d) →
      ∃ t, t < d ∧ Ech S P (x + t))
    {p : ℕ} (hp : Ech S P p) :
    (∃ j, p + 2 ≤ j ∧ j + 2 ≤ p + n ∧ Ech S P j) ∨
    (∃ k, Ech S P k ∧ Ech S P (k + 1) ∧ ∀ o, o < n → 3 ≤ o → S (k + o) → P (k + o) = P k) ∨
    (∀ o, o < n → 2 ≤ o → ¬ S (p + o)) := by
  by_cases hA : ∃ j, p + 2 ≤ j ∧ j + 2 ≤ p + n ∧ Ech S P j
  · exact Or.inl hA
  right
  have hA' : ∀ j, p + 2 ≤ j → j + 2 ≤ p + n → ¬ Ech S P j := fun j h1 h2 h3 => hA ⟨j, h1, h2, h3⟩
  obtain ⟨hp1, hp2, hp3⟩ := hp
  by_cases hE1 : Ech S P (p + 1)
  · left
    refine ⟨p, ⟨hp1, hp2, hp3⟩, hE1, fun o ho ho3 hso => ?_⟩
    obtain ⟨-, hs2, hq⟩ := hE1
    by_contra hne
    have b1 := hP2 (p + o); have b2 := hP2 p; have b3 := hP2 (p + 1); have b4 := hP2 (p + 1 + 1)
    have hne' : P (p + 1 + 1) ≠ P (p + 1 + 1 + (o - 2)) := by
      rw [show p + 1 + 1 + (o - 2) = p + o by omega]; omega
    obtain ⟨t, ht, he⟩ := hF (o - 2) (p + 1 + 1) (by omega) (by omega) hs2
      (by rw [show p + 1 + 1 + (o - 2) = p + o by omega]; exact hso) hne'
    exact hA' (p + 1 + 1 + t) (by omega) (by omega) he
  by_cases hE0 : Ech S P (p + n - 1)
  · left
    have hk1 : Ech S P (p + n - 1 + 1) := by
      rw [show p + n - 1 + 1 = p + n by omega]
      refine ⟨(hSp p).mpr hp1, ?_, ?_⟩
      · rw [show p + n + 1 = (p + 1) + n by omega]; exact (hSp _).mpr hp2
      · rw [hPp, show p + n + 1 = (p + 1) + n by omega, hPp]; exact hp3
    refine ⟨p + n - 1, hE0, hk1, fun o ho ho3 hso => ?_⟩
    obtain ⟨-, -, hq0⟩ := hE0
    have hso' : S (p + (o - 1)) := by
      rw [show p + n - 1 + o = (p + (o - 1)) + n by omega] at hso; exact (hSp _).mp hso
    have hPo : P (p + n - 1 + o) = P (p + (o - 1)) := by
      rw [show p + n - 1 + o = (p + (o - 1)) + n by omega, hPp]
    have hPk : P (p + n - 1 + 1) = P p := by rw [show p + n - 1 + 1 = p + n by omega, hPp]
    by_contra hne
    rw [hPo] at hne
    rw [hPk] at hq0
    have b1 := hP2 (p + (o - 1)); have b2 := hP2 p; have b3 := hP2 (p + 1)
    have b4 := hP2 (p + n - 1)
    have hne' : P (p + 1) ≠ P (p + 1 + (o - 2)) := by
      rw [show p + 1 + (o - 2) = p + (o - 1) by omega]; omega
    obtain ⟨t, ht, he⟩ := hF (o - 2) (p + 1) (by omega) (by omega) hp2
      (by rw [show p + 1 + (o - 2) = p + (o - 1) by omega]; exact hso') hne'
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · rw [Nat.add_zero] at he; exact hE1 he
    · exact hA' (p + 1 + t) (by omega) (by omega) he
  · right
    intro o ho ho2 hso
    have b1 := hP2 (p + o); have b2 := hP2 p; have b3 := hP2 (p + 1)
    by_cases hpo : P (p + o) = P (p + 1)
    · have hne : P (p + o) ≠ P (p + o + (n - o)) := by
        rw [show p + o + (n - o) = p + n by omega, hPp, hpo]; exact fun h => hp3 h.symm
      obtain ⟨t, ht, he⟩ := hF (n - o) (p + o) (by omega) (by omega) hso
        (by rw [show p + o + (n - o) = p + n by omega]; exact (hSp p).mpr hp1) hne
      by_cases hj : p + o + t = p + n - 1
      · rw [hj] at he; exact hE0 he
      · exact hA' (p + o + t) (by omega) (by omega) he
    · obtain ⟨t, ht, he⟩ := hF (o - 1) (p + 1) (by omega) (by omega) hp2
        (by rw [show p + 1 + (o - 1) = p + o by omega]; exact hso)
        (by rw [show p + 1 + (o - 1) = p + o by omega]; exact fun h => hpo h.symm)
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [Nat.add_zero] at he; exact hE1 he
      · exact hA' (p + 1 + t) (by omega) (by omega) he
end core
theorem m2 {n a : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
variable {V : Type*}
def Sv (G : SimpleGraph V) (cl : List V) (v : V) (t : ℕ) : Prop := G.Adj v (rim cl v t)
noncomputable def Pv [Fintype V] (G : SimpleGraph V) (cl : List V) (Y : Set V) (v : V) (t : ℕ) :
    ℕ := ecnt G (yf Y) (rim cl v) 0 t % 2
theorem crst161b [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (hopp : ∃ u ∈ cl, ∃ w ∈ cl, G.Adj v u ∧ G.Adj v w ∧ ¬ SameWheelParity G cl Y u w) :
    (∀ u ∈ cl, ∀ w ∈ cl, G.Adj v u → G.Adj v w → ¬ SameWheelParity G cl Y u w →
      (cl.idxOf w + cl.length - cl.idxOf u) % cl.length + 2 ≤ cl.length →
      ∃ t, t < (cl.idxOf w + cl.length - cl.idxOf u) % cl.length ∧
        RimEdgeComplete G cl (insert v Y) (cl.idxOf u + t)) ∧
    ((∃ k, k < cl.length ∧ RimEdgeComplete G cl Y k ∧
        ∀ u ∈ cl, (G.Adj v u ↔ (cyc cl k 0 = some u ∨ cyc cl k 1 = some u))) ∨
     (∃ k, k < cl.length ∧ RimEdgeComplete G cl (insert v Y) k ∧
        RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SameWheelParity G cl Y u p1) ∨
     IsWheel G cl (insert v Y)) := by
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  have hnd : cl.Nodup := hW.1.2.1
  have h6 : 6 ≤ cl.length := hW.2.1
  have hpos : 0 < cl.length := by omega
  have hYd := hW.2.2.2.2.1
  have hSp : ∀ t, Sv G cl v (t + cl.length) ↔ Sv G cl v t := by
    intro t; unfold Sv; rw [rim_per]
  have hPp : ∀ t, Pv G cl Y v (t + cl.length) = Pv G cl Y v t := by
    intro t; unfold Pv
    rw [ecnt_split G (yf Y) (rim cl v) (Nat.zero_le t) (show t ≤ t + cl.length by omega)]
    have := wh_total_even hB hW v t
    omega
  have hPm : ∀ t, Pv G cl Y v (t % cl.length) = Pv G cl Y v t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < cl.length
      · rw [Nat.mod_eq_of_lt ht]
      · rw [Nat.mod_eq_sub_mod (by omega), ih (t - cl.length) (by omega), ← hPp (t - cl.length),
          Nat.sub_add_cancel (by omega)]
  have hP2 : ∀ t, Pv G cl Y v t < 2 := fun t => Nat.mod_lt _ (by norm_num)
  have hswp : ∀ x y, SameWheelParity G cl Y (rim cl v x) (rim cl v y) ↔
      Pv G cl Y v x = Pv G cl Y v y := by
    intro x y
    rw [← rim_mod cl v x, ← rim_mod cl v y,
      wh_swp_iff hB hW v (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)]
    show Pv G cl Y v (x % cl.length) = Pv G cl Y v (y % cl.length) ↔ _
    rw [hPm, hPm]
  have hxc : ∀ t, Pv G cl Y v t ≠ Pv G cl Y v (t + 1) →
      XC G (yf Y) (rim cl v t) ∧ XC G (yf Y) (rim cl v (t + 1)) := by
    intro t h
    by_contra hn'
    apply h
    unfold Pv
    rw [ecnt_split G (yf Y) (rim cl v) (Nat.zero_le t) (Nat.le_succ t),
      ecnt_zero G (yf Y) (rim cl v) (i := t) (j := t + 1) (fun s h1 h2 => by
        obtain rfl : s = t := by omega
        exact hn'), Nat.add_zero]
  have hrec : ∀ t, Ech (Sv G cl v) (Pv G cl Y v) t → RimEdgeComplete G cl (insert v Y) t := by
    intro t ⟨h1, h2, h3⟩
    obtain ⟨x1, x2⟩ := hxc t h3
    rw [rec_iff hne v]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact h1.symm
      · exact (xc_iff.mp x1).2 y hy
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact h2.symm
      · exact (xc_iff.mp x2).2 y hy
  have hC : ∀ x d, 1 ≤ d → d + 2 ≤ cl.length → Sv G cl v x → Sv G cl v (x + d) →
      Pv G cl Y v x ≠ Pv G cl Y v (x + d) → d = 1 ∨ ∃ t, 0 < t ∧ t < d ∧ Sv G cl v (x + t) := by
    intro x d h1 h2 hx hy hp
    rcases SPGT.S16.crst_16_1_claim1 G hG cl Y hW v hvC hvY hvc x d h1 h2 (rim cl v x)
      (rim cl v (x + d)) (by rw [cyc_eq_rim hne v, Nat.add_zero]) (cyc_eq_rim hne v x d) hx hy
      (fun h => hp ((hswp x (x + d)).mp h)) with h | ⟨t, ht0, htd, y, hy', hvy⟩
    · exact Or.inl h
    · rw [cyc_eq_rim hne v] at hy'
      cases hy'
      exact Or.inr ⟨t, ht0, htd, hvy⟩
  have hF := chg_of_claim hC
  have hEm : ∀ t, Ech (Sv G cl v) (Pv G cl Y v) t →
      Ech (Sv G cl v) (Pv G cl Y v) (t % cl.length) := by
    rintro t ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · show G.Adj v (rim cl v (t % cl.length)); rw [rim_mod]; exact h1
    · show G.Adj v (rim cl v (t % cl.length + 1)); rw [rim_add_mod]; exact h2
    · rw [hPm, ← hPm (t % cl.length + 1), Nat.mod_add_mod, hPm]; exact h3
  have off : ∀ a z, a < cl.length → z < cl.length →
      ∃ o, o < cl.length ∧ rim cl v (a + o) = rim cl v z := by
    intro a z ha hz
    by_cases haz : a ≤ z
    · exact ⟨z - a, by omega, by rw [show a + (z - a) = z by omega]⟩
    · exact ⟨z + cl.length - a, by omega, by
        rw [show a + (z + cl.length - a) = z + cl.length by omega, rim_per]⟩
  refine ⟨fun u hu w hw hvu hvw hns harc => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_iff_rim v).mp hu
    obtain ⟨y, hy, rfl⟩ := (mem_iff_rim v).mp hw
    have hP : Pv G cl Y v x ≠ Pv G cl Y v y := fun h => hns ((hswp x y).mpr h)
    have hxy : x ≠ y := fun h => hP (by rw [h])
    rw [idxOf_rim hnd v hx, idxOf_rim hnd v hy] at harc ⊢
    rw [m2 (show y + cl.length - x < 2 * cl.length by omega)] at harc ⊢
    split_ifs at harc ⊢ with hlt
    · obtain ⟨t, ht, he⟩ := hF (y + cl.length - x) x (by omega) harc hvu
        (by rw [show x + (y + cl.length - x) = y + cl.length by omega]; exact (hSp y).mpr hvw)
        (by rw [show x + (y + cl.length - x) = y + cl.length by omega, hPp]; exact hP)
      exact ⟨t, ht, hrec _ he⟩
    · obtain ⟨t, ht, he⟩ := hF (y + cl.length - x - cl.length) x (by omega) harc hvu
        (by rw [show x + (y + cl.length - x - cl.length) = y by omega]; exact hvw)
        (by rw [show x + (y + cl.length - x - cl.length) = y by omega]; exact hP)
      exact ⟨t, ht, hrec _ he⟩
  obtain ⟨u, hu, w, hw, hvu, hvw, hns⟩ := hopp
  obtain ⟨x, hx, rfl⟩ := (mem_iff_rim v).mp hu
  obtain ⟨y, hy, rfl⟩ := (mem_iff_rim v).mp hw
  have hP : Pv G cl Y v x ≠ Pv G cl Y v y := fun h => hns ((hswp x y).mpr h)
  have key : ∀ a b, a < b → b < cl.length → Sv G cl v a → Sv G cl v b →
      Pv G cl Y v a ≠ Pv G cl Y v b → ∃ p, Ech (Sv G cl v) (Pv G cl Y v) p := by
    intro a b hab hb ha hb' hp
    by_cases hd : b - a + 2 ≤ cl.length
    · obtain ⟨t, -, he⟩ := hF (b - a) a (by omega) hd ha
        (by rw [show a + (b - a) = b by omega]; exact hb')
        (by rw [show a + (b - a) = b by omega]; exact hp)
      exact ⟨_, he⟩
    · refine ⟨b, hb', ?_, ?_⟩
      · rw [show b + 1 = a + cl.length by omega]; exact (hSp a).mpr ha
      · rw [show b + 1 = a + cl.length by omega, hPp]; exact fun h => hp h.symm
  obtain ⟨p, hp⟩ : ∃ p, Ech (Sv G cl v) (Pv G cl Y v) p := by
    rcases lt_trichotomy x y with h | h | h
    · exact key x y h hy hvu hvw hP
    · exact absurd (by rw [h]) hP
    · exact key y x h hx hvw hvu (fun e => hP e.symm)
  have hp0 := hEm p hp
  have hp0lt : p % cl.length < cl.length := Nat.mod_lt _ hpos
  rcases core h6 hSp hPp hP2 hF hp0 with ⟨j, hj1, hj2, hj⟩ | ⟨k, hk, hk1, hko⟩ | hno
  · 
    right; right
    obtain ⟨y0, hy0, hny0⟩ : ∃ y ∈ Y, ¬ G.Adj v y := by
      by_contra h; push_neg at h; exact hvc h
    have hcadj : Gᶜ.Adj v y0 :=
      (SimpleGraph.compl_adj G v y0).mpr ⟨fun e => hvY (by rw [e]; exact hy0), hny0⟩
    set i := p % cl.length with hi
    have hj0 : j % cl.length = if j < cl.length then j else j - cl.length := m2 (by omega)
    have hi1 : (i + 1) % cl.length = if i + 1 < cl.length then i + 1 else i + 1 - cl.length :=
      m2 (by omega)
    have hjm := Nat.mod_lt j hpos
    have hj01 : (j % cl.length + 1) % cl.length =
        if j % cl.length + 1 < cl.length then j % cl.length + 1
        else j % cl.length + 1 - cl.length := m2 (by omega)
    refine ⟨hW.1, h6, ⟨v, Set.mem_insert _ _⟩, conn_insert hW.2.2.2.1 hy0 hcadj,
      fun z hz hm => ?_, i, j % cl.length, hp0lt, hjm, ?_, ?_, ?_, hrec _ hp0, hrec _ (hEm j hj)⟩
    · rcases Set.mem_insert_iff.mp hm with rfl | hm
      · exact hvC hz
      · exact hYd z hz hm
    · rw [hj0]; split_ifs <;> omega
    · rw [hi1, hj0]; split_ifs <;> omega
    · rw [hj01, hj0]; split_ifs <;> omega
  · 
    right; left
    refine ⟨k % cl.length, Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
    · have := hrec _ hk
      rw [rec_iff hne v] at this ⊢
      rw [rim_mod, rim_add_mod]; exact this
    · have := hrec _ hk1
      rw [rec_iff hne v] at this ⊢
      rw [rim_add_mod, Nat.add_assoc, rim_add_mod]; exact this
    · intro p1 hp1 u hu hvu h0 h1 h2
      rw [cyc_eq_rim hne v, Nat.add_zero, rim_mod] at hp1
      cases hp1
      obtain ⟨z, hz, rfl⟩ := (mem_iff_rim v).mp hu
      obtain ⟨o, ho, hoz⟩ := off (k % cl.length) z (Nat.mod_lt _ hpos) hz
      rw [rim_add_mod] at hoz
      have hcy : ∀ t, cyc cl (k % cl.length) t = some (rim cl v (k + t)) := fun t => by
        rw [cyc_eq_rim hne v, rim_add_mod]
      have ho3 : 3 ≤ o := by
        by_contra hlt
        interval_cases o
        · exact h0 (by rw [hcy, ← hoz])
        · exact h1 (by rw [hcy, ← hoz])
        · exact h2 (by rw [hcy, ← hoz])
      have := hko o ho ho3 (by show G.Adj v (rim cl v (k + o)); rw [hoz]; exact hvu)
      rw [← hoz]
      exact (hswp _ _).mpr this
  · 
    left
    refine ⟨p % cl.length, hp0lt, ?_, fun u hu => ⟨fun hvu => ?_, fun h => ?_⟩⟩
    · obtain ⟨x1, x2⟩ := hxc _ hp0.2.2
      rw [rec_iff hne v]
      exact ⟨(xc_iff.mp x1).2, (xc_iff.mp x2).2⟩
    · obtain ⟨z, hz, rfl⟩ := (mem_iff_rim v).mp hu
      obtain ⟨o, ho, hoz⟩ := off (p % cl.length) z hp0lt hz
      have ho2 : o < 2 := by
        by_contra hge
        exact hno o ho (by omega) (by show G.Adj v (rim cl v (p % cl.length + o)); rw [hoz]; exact hvu)
      interval_cases o
      · left; rw [cyc_eq_rim hne v, hoz]
      · right; rw [cyc_eq_rim hne v, hoz]
    · rcases h with h | h <;> rw [cyc_eq_rim hne v] at h <;> cases h
      · rw [Nat.add_zero]; exact hp0.1
      · exact hp0.2.1
end SPGT.S16D
open StrongPerfectGraph.Main SPGT SPGT.S16
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (hopp : ∃ u ∈ cl, ∃ w ∈ cl, G.Adj v u ∧ G.Adj v w ∧ ¬ SameWheelParity G cl Y u w) :
    (∀ u ∈ cl, ∀ w ∈ cl, G.Adj v u → G.Adj v w → ¬ SameWheelParity G cl Y u w →
      (cl.idxOf w + cl.length - cl.idxOf u) % cl.length + 2 ≤ cl.length →
      ∃ t, t < (cl.idxOf w + cl.length - cl.idxOf u) % cl.length ∧
        RimEdgeComplete G cl (insert v Y) (cl.idxOf u + t)) ∧
    ((∃ k, k < cl.length ∧ RimEdgeComplete G cl Y k ∧
        ∀ u ∈ cl, (G.Adj v u ↔ (cyc cl k 0 = some u ∨ cyc cl k 1 = some u))) ∨
     (∃ k, k < cl.length ∧ RimEdgeComplete G cl (insert v Y) k ∧
        RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SameWheelParity G cl Y u p1) ∨
     IsWheel G cl (insert v Y)) :=
  SPGT.S16D.crst161b G hG cl Y hW v hvC hvY hvc hopp
