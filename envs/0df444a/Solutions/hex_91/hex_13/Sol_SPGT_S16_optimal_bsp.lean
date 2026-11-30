-- Prove2me | solution 1 for SPGT.S16.optimal_bsp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:40.030766+00:00
-- url     : https://prove2.me/submissions/898cdf25-c27e-4354-96a3-8f714f7d86c1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_28.hex_ee.Thm_SPGT_S16_crst_15_1
import Theorems.hex_f3.hex_85.Thm_SPGT_S16_crst_16_2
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
theorem complete_insert {G : SimpleGraph V} {a v : V} {Y : Set V} :
    IsCompleteTo G a (insert v Y) ↔ G.Adj a v ∧ IsCompleteTo G a Y := by
  unfold IsCompleteTo; simp
theorem wheel_four [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (hW : IsWheel G cl Y) (d : V) :
    ∃ i j, i < cl.length ∧ j < cl.length ∧
      IsCompleteTo G (rim cl d i) Y ∧ IsCompleteTo G (rim cl d (i + 1)) Y ∧
      IsCompleteTo G (rim cl d j) Y ∧ IsCompleteTo G (rim cl d (j + 1)) Y ∧
      rim cl d i ≠ rim cl d j ∧ rim cl d i ≠ rim cl d (j + 1) ∧ rim cl d (i + 1) ≠ rim cl d j ∧
      rim cl d (i + 1) ≠ rim cl d (j + 1) ∧ rim cl d i ≠ rim cl d (i + 1) ∧
      rim cl d j ≠ rim cl d (j + 1) ∧ ¬ G.Adj (rim cl d i) (rim cl d j) := by
  have hc := wh_rimHole hW d
  have hne := wh_ne_nil hW
  obtain ⟨_, h6, _, _, _, i, j, hi, hj, d1, d2, d3, hri, hrj⟩ := hW
  rw [rec_iff hne d] at hri hrj
  have hn := h6
  have m1 : ∀ a b, rim cl d a = rim cl d b → a % cl.length = b % cl.length := hc.inj
  refine ⟨i, j, hi, hj, hri.1, hri.2, hrj.1, hrj.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact d1 this
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hi] at this; exact d3 this
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hj] at this; exact d2 this
  · intro h; have := m1 _ _ h
    rw [succ_mod_eq' hi, succ_mod_eq' hj] at this
    split_ifs at this <;> omega
  · intro h; have := m1 _ _ h
    rw [Nat.mod_eq_of_lt hi, succ_mod_eq' hi] at this
    split_ifs at this <;> omega
  · intro h; have := m1 _ _ h
    rw [Nat.mod_eq_of_lt hj, succ_mod_eq' hj] at this
    split_ifs at this <;> omega
  · rw [hc.adj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; omega
theorem pattern_rot {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (s : ℕ) (z : V)
    (Q : ℕ → Prop)
    (hz : ∀ i a, ((List.range n).map (fun t => c (s + t)))[i]? = some a → (G.Adj z a ↔ Q i))
    (t : ℕ) : G.Adj z (c t) ↔ Q ((t + n - s % n) % n) := by
  obtain ⟨h1, h2⟩ := rot_idx hc s t
  rw [← h2]
  exact hz _ _ (getElem?_range_map_of_lt _ _ _ h1)
theorem rot_idx_inj {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (s : ℕ)
    {t1 t2 : ℕ} (h : c t1 ≠ c t2) : (t1 + n - s % n) % n ≠ (t2 + n - s % n) % n := by
  intro he
  apply h
  rw [← (rot_idx hc s t1).2, ← (rot_idx hc s t2).2, he]
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem z_conn [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F6 G)
    (hno : ¬ AdmitsBalancedSkewPartition G) {Y : Set V} {y0 x0 : V} (hy0 : y0 ∈ Y)
    (hx0 : IsCompleteTo G x0 Y) : IsConnectedSet G {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} := by
  by_contra hnc
  apply hno
  refine SPGT.S16.crst_15_1 G hG {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y}
    {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y}ᶜ ⟨disjoint_compl_right, Set.union_compl_self _, hnc, ?_⟩
  intro hconn
  have hx0' : x0 ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y}ᶜ := by simp [hx0]
  have hy0' : y0 ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y}ᶜ := by simp [hy0]
  obtain ⟨p⟩ := hconn x0 hx0' y0 hy0'
  have hny : ¬ IsCompleteTo G y0 Y := fun h => G.loopless.irrefl _ (h y0 hy0)
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {a | IsCompleteTo G a.1 Y} hx0 hny
  have hadj := d.adj
  have hsnd := d.snd.2
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_not] at hsnd
  have hsY : d.snd.1 ∈ Y := by
    by_contra hh; exact hd2 (hsnd hh)
  have h1 : G.Adj d.fst.1 d.snd.1 := hd1 _ hsY
  have h2 : Gᶜ.Adj d.fst.1 d.snd.1 := hadj
  exact h2.2 h1
theorem walk_of_conn {G : SimpleGraph V} {Z : Set V} (hZ : IsConnectedSet G Z) {a b : V}
    (ha : a ∈ Z) (hb : b ∈ Z) :
    ∃ (wk : ℕ → V) (m : ℕ), wk 0 = a ∧ wk m = b ∧ (∀ t, t ≤ m → wk t ∈ Z) ∧
      ∀ t, t < m → G.Adj (wk t) (wk (t + 1)) := by
  obtain ⟨W⟩ := hZ a ha b hb
  refine ⟨fun t => (W.getVert t).1, W.length, by simp, by simp, fun t _ => (W.getVert t).2,
    fun t ht => ?_⟩
  exact W.adj_getVert_succ ht
theorem seg_conn {G : SimpleGraph V} {wk : ℕ → V} {i j : ℕ}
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
      have : (G.induce {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z}).Adj
          ⟨wk (t + d), t + d, by omega, by omega, rfl⟩ ⟨wk (t + (d + 1)), t + (d + 1), by omega, htd, rfl⟩ := by
        show G.Adj (wk (t + d)) (wk (t + (d + 1)))
        exact hadj (t + d) (by omega) (by omega)
      exact this.reachable
  intro x hx y hy
  obtain ⟨tx, hx1, hx2, rfl⟩ := hx
  obtain ⟨ty, hy1, hy2, rfl⟩ := hy
  rcases le_total tx ty with h | h
  · have := key (ty - tx) tx hx1 (by omega)
    simp only [show tx + (ty - tx) = ty by omega] at this
    exact this
  · have := key (tx - ty) ty hy1 (by omega)
    simp only [show ty + (tx - ty) = tx by omega] at this
    exact this.symm
theorem find_pair {G : SimpleGraph V} {Z R : Set V} (P : V → V → Prop)
    (hrefl : ∀ a, a ∈ R → P a a) (htrans : ∀ a b c, a ∈ R → b ∈ R → c ∈ R → ¬ P a c →
      ¬ P a b ∨ ¬ P b c)
    (hadjP : ∀ a b, a ∈ R → b ∈ R → a ∈ Z → b ∈ Z → G.Adj a b → P a b)
    (wk : ℕ → V) (m : ℕ) (hZ : ∀ t, t ≤ m → wk t ∈ Z)
    (hadj : ∀ t, t < m → G.Adj (wk t) (wk (t + 1))) (h0 : wk 0 ∈ R) (hm : wk m ∈ R)
    (hP : ¬ P (wk 0) (wk m)) :
    ∃ i d, i + d ≤ m ∧ 2 ≤ d ∧ wk i ∈ R ∧ wk (i + d) ∈ R ∧ ¬ P (wk i) (wk (i + d)) ∧
      ∀ t, i < t → t < i + d → wk t ∉ R := by
  classical
  have hex : ∃ d, ∃ i, i + d ≤ m ∧ wk i ∈ R ∧ wk (i + d) ∈ R ∧ ¬ P (wk i) (wk (i + d)) :=
    ⟨m, 0, by omega, h0, by simpa using hm, by simpa using hP⟩
  obtain ⟨i, hi, hiR, hdR, hnP⟩ := Nat.find_spec hex
  have hmin := fun d' (h : d' < Nat.find hex) => Nat.find_min hex h
  refine ⟨i, Nat.find hex, hi, ?_, hiR, hdR, hnP, ?_⟩
  · by_contra hlt
    interval_cases h : Nat.find hex
    · simp at hnP; exact hnP (hrefl _ hiR)
    · exact hnP (hadjP _ _ hiR hdR (hZ _ (by omega)) (hZ _ (by omega)) (hadj i (by omega)))
  · intro t ht1 ht2 htR
    rcases htrans _ _ _ hiR htR hdR hnP with h | h
    · exact hmin (t - i) (by omega) ⟨i, by omega, hiR, by rw [show i + (t - i) = t by omega]; exact htR,
        by rw [show i + (t - i) = t by omega]; exact h⟩
    · exact hmin (i + Nat.find hex - t) (by omega) ⟨t, by omega, htR,
        by rw [show t + (i + Nat.find hex - t) = i + Nat.find hex by omega]; exact hdR,
        by rw [show t + (i + Nat.find hex - t) = i + Nat.find hex by omega]; exact h⟩
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem reroute [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hB : IsBerge G) {cl : List V}
    {Y : Set V} (hO : IsOddWheel G cl Y)
    (hopt3 : ∀ (cl' : List V), IsOddWheel G cl' Y →
      arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y 0 cl'.length)
    (d : V) (k : ℕ)
    (hk0 : IsCompleteTo G (rim cl d k) Y) (hk1 : IsCompleteTo G (rim cl d (k + 1)) Y)
    (hk2 : IsCompleteTo G (rim cl d (k + 2)) Y)
    (f : List V) (hf : f ≠ []) (hfC : ∀ x ∈ f, x ∉ cl) (hfY : ∀ x ∈ f, x ∉ Y)
    (hfn : ∀ x ∈ f, ¬ IsCompleteTo G x Y)
    (hP : IsInducedPath G (rim cl d k :: f ++ [rim cl d (k + 2)]))
    (hfar : ∀ x ∈ f, ∀ t, 3 ≤ t → t < cl.length → ¬ G.Adj x (rim cl d (k + t))) : False := by
  classical
  have hW := isWheel_of_odd hO
  have hc := wh_rimHole hW d
  have hne := wh_ne_nil hW
  have h6 : 6 ≤ cl.length := hO.2.1
  have hpos : 0 < cl.length := by omega
  have hYne : Y.Nonempty := hO.2.2.1
  have hYd : ∀ z ∈ cl, z ∉ Y := hO.2.2.2.2.1
  have hmem : ∀ t, rim cl d t ∈ cl := rim_mem hne d
  have hper : ∀ t, rim cl d (t + cl.length) = rim cl d t := rim_per cl d
  have cY : ∀ r, IsCompleteTo G (rim cl d r) Y ↔ XC G (yf Y) (rim cl d r) :=
    fun r => by rw [xc_iff]; exact ⟨fun h => ⟨hYd _ (hmem r), h⟩, fun h => h.2⟩
  set L := rim cl d k :: f ++ [rim cl d (k + 2)] with hL
  set m := f.length with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact List.length_pos_iff.mpr hf
  have hLlen : L.length = m + 2 := by simp [hL, hm]
  have hq := IP_of_isInducedPath hP d
  rw [hLlen, show m + 2 - 1 = m + 1 by omega] at hq
  set q : ℕ → V := fun t => L.getD t d with hqdef
  have hq0 : q 0 = rim cl d k := by simp [hqdef, hL]
  have hqm : q (m + 1) = rim cl d (k + 2) := by
    simp only [hqdef, hL]
    rw [List.getD_eq_getElem _ _ (by simp [hm])]
    simp [hm]
  have hqf : ∀ j, j < m → q (j + 1) ∈ f := by
    intro j hj
    simp only [hqdef, hL]
    rw [List.getD_eq_getElem _ _ (by simp [hm]; omega)]
    simp only [List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega)]
    exact List.getElem_mem _
  have hπ : IP G (fun t => rim cl d (k + 2 + t)) (cl.length - 2) := (hc.shift (k + 2)).ip (by omega)
  have hπend : rim cl d (k + 2 + (cl.length - 2)) = rim cl d k := by
    rw [show k + 2 + (cl.length - 2) = k + cl.length by omega, hper]
  have hq' : IP G (fun j => q (j + 1)) (m - 1) := by
    have := hq.sub 1 m (by omega) (by omega)
    refine ⟨fun a b ha hb hab => this.inj a b ha hb (by simpa [Nat.add_comm] using hab),
      fun a b ha hb => ?_⟩
    have h := this.adj a b ha hb
    simp only [Nat.add_comm 1] at h
    exact h
  have hfnotrim : ∀ j t, j < m → q (j + 1) ≠ rim cl d t := fun j t hj h =>
    hfC _ (hqf j hj) (h ▸ hmem t)
  have hadjp1 : ∀ j, j ≤ m - 1 → (G.Adj (rim cl d k) (q (j + 1)) ↔ j = 0) := by
    intro j hj
    rw [← hq0, hq.adj 0 (j + 1) (by omega) (by omega)]; omega
  have hadjp3 : ∀ j, j ≤ m - 1 → (G.Adj (rim cl d (k + 2)) (q (j + 1)) ↔ j = m - 1) := by
    intro j hj
    rw [← hqm, hq.adj (m + 1) (j + 1) (by omega) (by omega)]; omega
  have hIH := hole_of_append hπ hq' (fun i j hi hj h => hfnotrim j _ (by omega) h.symm)
    (by
      intro i j hi hj
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.add_zero, hadjp3 j hj]
        constructor
        · intro h; right; exact ⟨rfl, h⟩
        · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
          · omega
          · exact h2
      · by_cases hin : i = cl.length - 2
        · subst hin
          rw [hπend, hadjp1 j hj]
          constructor
          · intro h; left; exact ⟨rfl, h⟩
          · rintro (⟨-, h2⟩ | ⟨h1, h2⟩)
            · exact h2
            · omega
        · rw [G.adj_comm]
          constructor
          · intro h
            have := hfar _ (hqf j (by omega)) (i + 2) (by omega) (by omega)
            rw [show k + (i + 2) = k + 2 + i by omega] at this
            exact absurd h this
          · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega)
    (by omega)
  set n' := cl.length - 2 + (m - 1) + 2 with hn'
  set κ := app (fun t => rim cl d (k + 2 + t)) (cl.length - 2) (fun j => q (j + 1)) with hκ
  have hκπ : ∀ t, t ≤ cl.length - 2 → κ t = rim cl d (k + 2 + t) := fun t ht => app_le ht
  have hκf : ∀ j, j ≤ m - 1 → κ (cl.length - 2 + 1 + j) = q (j + 1) := by
    intro j hj
    rw [hκ, app_gt (by omega)]; congr 2; omega
  have hκn' : κ n' = rim cl d (k + 2) := by
    rw [hκ, app_gt (by omega), show n' - (cl.length - 2) - 1 + 1 = m + 1 by omega, hqm]
  have hκ0 : κ 0 = rim cl d (k + 2) := by rw [hκπ 0 (by omega)]
  have hn'6 : 6 ≤ n' := by omega
  have hn'pos : 0 < n' := by omega
  have hCl : IsHole G ((List.range n').map κ) := isHole_of_IHole hIH
  have hlen : ((List.range n').map κ).length = n' := by simp
  have hneC : (List.range n').map κ ≠ [] := by
    intro h'; have := congrArg List.length h'; rw [hlen] at this; simp at this
  have hrimC : ∀ r, rim ((List.range n').map κ) d r = κ (r % n') :=
    fun r => rim_range_map κ n' d r hn'pos
  have hκnot : ∀ t, n' - (m - 1) - 1 ≤ t → t < n' → ¬ IsCompleteTo G (κ t) Y := by
    intro t h1 h2
    rw [show t = cl.length - 2 + 1 + (t - (cl.length - 2 + 1)) by omega,
      hκf _ (by omega)]
    exact hfn _ (hqf _ (by omega))
  have hYdC : ∀ z ∈ (List.range n').map κ, z ∉ Y := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    rw [List.mem_range] at hr
    by_cases hr' : r ≤ cl.length - 2
    · rw [hκπ r hr']; exact hYd _ (hmem _)
    · rw [show r = cl.length - 2 + 1 + (r - (cl.length - 2 + 1)) by omega, hκf _ (by omega)]
      exact hfY _ (hqf _ (by omega))
  have cntC : arcCount G cl Y 0 cl.length = 2 + ecnt G (yf Y) (rim cl d) (k + 2) (k + cl.length) := by
    rw [arcCount_eq hne d hYd, Nat.zero_add, ← ecnt_full hc.per k,
      ecnt_split G (yf Y) (rim cl d) (show k ≤ k + 2 by omega) (show k + 2 ≤ k + cl.length by omega),
      ecnt_split G (yf Y) (rim cl d) (show k ≤ k + 1 by omega) (show k + 1 ≤ k + 2 by omega),
      ecnt_one G (yf Y) (rim cl d) ⟨(cY _).mp hk0, (cY _).mp hk1⟩,
      ecnt_one G (yf Y) (rim cl d) ⟨(cY _).mp hk1, (cY _).mp hk2⟩]
  have cntκ : ecnt G (yf Y) κ 0 n' = ecnt G (yf Y) (rim cl d) (k + 2) (k + cl.length) := by
    rw [ecnt_split G (yf Y) κ (show 0 ≤ cl.length - 2 by omega) (show cl.length - 2 ≤ n' by omega)]
    have z : ecnt G (yf Y) κ (cl.length - 2) n' = 0 := by
      apply ecnt_zero; intro r h1 h2 hh
      by_cases hr : r = cl.length - 2
      · exact hκnot (r + 1) (by omega) (by omega) (xc_iff.mp hh.2).2
      · exact hκnot r (by omega) (by omega) (xc_iff.mp hh.1).2
    rw [z, Nat.add_zero]
    have e := ecnt_shift G (yf Y) (rim cl d) (k + 2) 0 (cl.length - 2)
    rw [Nat.add_zero, show k + 2 + (cl.length - 2) = k + cl.length by omega] at e
    rw [← e]
    apply ecnt_congr
    intro r h1 h2
    exact hκπ r h2
  have cntC' : arcCount G ((List.range n').map κ) Y 0 ((List.range n').map κ).length =
      ecnt G (yf Y) κ 0 n' := by
    rw [arcCount_eq hneC d hYdC, hlen, Nat.zero_add]
    apply ecnt_congr
    intro r h1 h2
    rw [hrimC]
    rcases Nat.lt_or_ge r n' with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show r = n' by omega, Nat.mod_self, hκ0, hκn']
  have htotal := wh_total_even hB hW d k
  have hev' : ecnt G (yf Y) κ 0 n' % 2 = 0 := by
    rw [cntκ]
    rw [ecnt_split G (yf Y) (rim cl d) (show k ≤ k + 2 by omega)
      (show k + 2 ≤ k + cl.length by omega),
      ecnt_split G (yf Y) (rim cl d) (show k ≤ k + 1 by omega) (show k + 1 ≤ k + 2 by omega),
      ecnt_one G (yf Y) (rim cl d) ⟨(cY _).mp hk0, (cY _).mp hk1⟩,
      ecnt_one G (yf Y) (rim cl d) ⟨(cY _).mp hk1, (cY _).mp hk2⟩] at htotal
    omega
  have cκ : ∀ t, t ≤ cl.length - 2 → (IsCompleteTo G (κ t) Y ↔ IsCompleteTo G (rim cl d (k + 2 + t)) Y) :=
    fun t ht => by rw [hκπ t ht]
  obtain ⟨s, k', hs, hk', hk'n, hseg, hspre, hspost⟩ := odd_seg_of hO d
  obtain ⟨hσ, hσe⟩ := rot_idx hc (k + 2) s
  set σ := (s + cl.length - (k + 2) % cl.length) % cl.length with hσdef
  have hcs : ∀ t, rim cl d (k + 2 + σ + t) = rim cl d (s + t) := by
    intro t
    have := hc.inj _ _ hσe
    rw [← hc.mod (k + 2 + σ + t), ← hc.mod (s + t), Nat.add_mod, this, ← Nat.add_mod]
  have hp2 : rim cl d (k + 2 + (cl.length - 1)) = rim cl d (k + 1) := by
    rw [show k + 2 + (cl.length - 1) = k + 1 + cl.length by omega, hper]
  have hσ1 : 1 ≤ σ := by
    by_contra h0
    have h0' : σ = 0 := by omega
    apply hspre
    rw [show s + cl.length - 1 = (s + (cl.length - 1)) by omega, ← hcs, h0', Nat.add_zero, hp2]
    exact hk1
  have hσn : σ < cl.length := hσ
  have hpreS : ¬ IsCompleteTo G (rim cl d (k + 2 + σ - 1)) Y := by
    rw [← hper, show k + 2 + σ - 1 + cl.length = k + 2 + σ + (cl.length - 1) by omega, hcs,
      show s + (cl.length - 1) = s + cl.length - 1 by omega]; exact hspre
  have hpostS : ∀ t, k + 2 + σ + k' + 1 = t → ¬ IsCompleteTo G (rim cl d t) Y := by
    intro t ht; rw [← ht, show k + 2 + σ + k' + 1 = k + 2 + σ + (k' + 1) by omega, hcs,
      ← Nat.add_assoc]; exact hspost
  have hsegS : ∀ t, t ≤ k' → IsCompleteTo G (rim cl d (k + 2 + σ + t)) Y := fun t ht => by
    rw [hcs]; exact hseg t ht
  obtain ⟨a', k'', hk''odd, ha'k, hrun, hpre', hpost'⟩ : ∃ a' k'', Odd k'' ∧
      a' + k'' + 1 ≤ cl.length - 1 ∧ (∀ t, t ≤ k'' → IsCompleteTo G (κ (a' + t)) Y) ∧
      ¬ IsCompleteTo G (κ ((a' + n' - 1) % n')) Y ∧ ¬ IsCompleteTo G (κ (a' + k'' + 1)) Y := by
    have hpreA : ¬ IsCompleteTo G (κ ((σ + n' - 1) % n')) Y := by
      rw [show σ + n' - 1 = (σ - 1) + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        hκπ _ (by omega), show k + 2 + (σ - 1) = k + 2 + σ - 1 by omega]
      exact hpreS
    by_cases hcase : σ + k' ≤ cl.length - 2
    · have hlt : σ + k' + 1 ≤ cl.length - 2 := by
        by_contra hh
        apply hpostS (k + 2 + (cl.length - 1)) (by omega)
        rw [hp2]; exact hk1
      refine ⟨σ, k', hk', by omega, fun t ht => ?_, hpreA, ?_⟩
      · rw [hκπ _ (by omega), ← Nat.add_assoc]; exact hsegS t ht
      · rw [hκπ _ (by omega)]; exact hpostS _ (by omega)
    · have hge : cl.length ≤ σ + k' := by
        by_contra hh
        apply hpostS (k + 2 + cl.length) (by omega)
        rw [show k + 2 + cl.length = (k + 2) + cl.length by omega, hper]; exact hk2
      have hσle : σ ≤ cl.length - 2 := by
        by_contra hh
        have : σ = cl.length - 1 := by omega
        apply hpreS
        rw [this, show k + 2 + (cl.length - 1) - 1 = k + cl.length by omega, hper]; exact hk0
      rcases Nat.even_or_odd (cl.length - 2 - σ) with hev | hod
      · have hodB : Odd (σ + k' - cl.length) := by
          rcases hev with ⟨x, hx⟩; rcases hk' with ⟨y, hy⟩; exact ⟨y - x - 1, by omega⟩
        refine ⟨0, σ + k' - cl.length, hodB, by omega, fun t ht => ?_, ?_, ?_⟩
        · rw [Nat.zero_add, hκπ _ (by omega), ← hper,
            show k + 2 + t + cl.length = k + 2 + σ + (cl.length - σ + t) by omega]
          exact hsegS _ (by omega)
        · rw [Nat.mod_eq_of_lt (show 0 + n' - 1 < n' by omega), Nat.zero_add,
            show n' - 1 = cl.length - 2 + 1 + (m - 1) by omega, hκf _ le_rfl]
          exact hfn _ (hqf _ (by omega))
        · rw [Nat.zero_add, hκπ _ (by omega), ← hper]
          exact hpostS _ (by omega)
      · refine ⟨σ, cl.length - 2 - σ, hod, by omega, fun t ht => ?_, hpreA, ?_⟩
        · rw [hκπ _ (by omega), ← Nat.add_assoc]; exact hsegS t (by omega)
        · rw [show σ + (cl.length - 2 - σ) + 1 = cl.length - 2 + 1 + 0 by omega, hκf 0 (by omega)]
          exact hfn _ (hqf _ (by omega))
  have hrunX : ∀ r, a' ≤ r → r ≤ a' + k'' → XC G (yf Y) (κ r) := by
    intro r h1 h2
    rw [xc_iff]
    refine ⟨fun hY => hYdC _ (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩) hY, ?_⟩
    have := hrun (r - a') (by omega)
    rwa [show a' + (r - a') = r by omega] at this
  have hrE := ecnt_run (G := G) (X := yf Y) (c := κ) a' (a' + k'') (by omega) hrunX
  have hsplit1 := ecnt_split G (yf Y) κ (Nat.zero_le a') (show a' ≤ n' by omega)
  have hsplit2 := ecnt_split G (yf Y) κ (show a' ≤ a' + k'' by omega) (show a' + k'' ≤ n' by omega)
  obtain ⟨e, he1, he2, hsep, hXe, hXe1⟩ : ∃ e, e + 1 ≤ cl.length - 2 ∧ e < n' ∧
      (e + 2 ≤ a' ∨ a' + k'' + 1 ≤ e) ∧ XC G (yf Y) (κ e) ∧ XC G (yf Y) (κ (e + 1)) := by
    have hnc : ∀ r, cl.length - 1 ≤ r → r < n' → ¬ XC G (yf Y) (κ r) :=
      fun r h1 h2 h => hκnot r (by omega) h2 (xc_iff.mp h).2
    obtain ⟨w, hw⟩ := id hk''odd
    rcases Nat.even_or_odd (ecnt G (yf Y) κ 0 a') with hev | hod
    · have : ecnt G (yf Y) κ (a' + k'') n' % 2 = 1 := by
        rcases hev with ⟨x, hx⟩; omega
      obtain ⟨e, h1, h2, h3, h4⟩ := ecnt_pos G (yf Y) κ this
      have hne : e ≠ a' + k'' := by
        rintro rfl; exact hpost' (xc_iff.mp h4).2
      have he' : e + 1 ≤ cl.length - 2 := by
        by_contra hh
        by_cases he1 : e + 1 < n'
        · exact hnc (e + 1) (by omega) he1 h4
        · exact hnc e (by omega) (by omega) h3
      exact ⟨e, he', by omega, Or.inr (by omega), h3, h4⟩
    · obtain ⟨e, h1, h2, h3, h4⟩ := ecnt_pos G (yf Y) κ (Nat.odd_iff.mp hod)
      have hne : e + 1 ≠ a' := by
        intro h
        apply hpre'
        rw [show a' + n' - 1 = e + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (xc_iff.mp h3).2
      exact ⟨e, by omega, by omega, Or.inl (by omega), h3, h4⟩
  have hrC : ∀ r, r < n' → rim ((List.range n').map κ) d r = κ r := fun r hr => by
    rw [hrimC, Nat.mod_eq_of_lt hr]
  have cC : ∀ r, r < n' → XC G (yf Y) (κ r) →
      IsCompleteTo G (rim ((List.range n').map κ) d r) Y := fun r hr h => by
    rw [hrC r hr]; exact (xc_iff.mp h).2
  have ha0 : XC G (yf Y) (κ a') := hrunX a' le_rfl (by omega)
  have ha1 : XC G (yf Y) (κ (a' + 1)) := hrunX (a' + 1) (by omega)
    (by obtain ⟨w, hw⟩ := id hk''odd; omega)
  have hsegC : ∀ t, t ≤ k'' → IsCompleteTo G (rim ((List.range n').map κ) d (a' + t)) Y :=
    fun t ht => by rw [hrC _ (by omega)]; exact hrun t ht
  have hpreC : ¬ IsCompleteTo G (rim ((List.range n').map κ) d
      (a' + ((List.range n').map κ).length - 1)) Y := by
    rw [hlen, hrimC]; exact hpre'
  have hpostC : ¬ IsCompleteTo G (rim ((List.range n').map κ) d (a' + k'' + 1)) Y := by
    rw [hrC _ (by omega)]; exact hpost'
  have hOW : IsOddWheel G ((List.range n').map κ) Y := by
    obtain ⟨w', hw'⟩ := id hk''odd
    rcases hsep with h1 | h1
    · exact isOddWheel_mk hCl (by rw [hlen]; omega) hYne hO.2.2.2.1 hYdC d e a'
        (by rw [hlen]; omega) h1 (by rw [hlen]; omega) (cC e (by omega) hXe)
        (cC (e + 1) (by omega) hXe1) (cC a' (by omega) ha0) (cC (a' + 1) (by omega) ha1)
        a' k'' hk''odd (by rw [hlen]; omega) hsegC hpreC hpostC
    · exact isOddWheel_mk hCl (by rw [hlen]; omega) hYne hO.2.2.2.1 hYdC d a' e
        (by rw [hlen]; omega) (by omega) (by rw [hlen]; omega) (cC a' (by omega) ha0)
        (cC (a' + 1) (by omega) ha1) (cC e (by omega) hXe) (cC (e + 1) (by omega) hXe1)
        a' k'' hk''odd (by rw [hlen]; omega) hsegC hpreC hpostC
  have := hopt3 _ hOW
  rw [cntC', cntκ, cntC] at this
  omega
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_adj_cases {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) {x y : ℕ}
    (hxy : G.Adj (rim cl d x) (rim cl d y)) :
    rim cl d y = rim cl d (x + 1) ∨ rim cl d x = rim cl d (y + 1) := by
  rcases ((rimHole_of_isHole h d).adj x y).mp hxy with h1 | h1
  · left; rw [← rim_mod cl d y, ← h1, rim_mod]
  · right; rw [← rim_mod cl d x, ← h1, rim_mod]
theorem rim_inj_succ {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) {x y : ℕ}
    (hxy : rim cl d (x + 1) = rim cl d (y + 1)) : rim cl d x = rim cl d y := by
  have h1 := (rimHole_of_isHole h d).inj _ _ hxy
  have h2 : x % cl.length = y % cl.length := Nat.ModEq.add_right_cancel' 1 h1
  rw [← rim_mod cl d x, h2, rim_mod]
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
theorem bsp_proof [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (hclaim : ∀ v, v ∉ cl → v ∉ Y → ¬ IsCompleteTo G v Y → ∀ u ∈ cl, ∀ w ∈ cl,
      G.Adj v u → G.Adj v w → u ≠ w → ¬ G.Adj u w → SameWheelParity G cl Y u w) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hB : IsBerge G := hG.1.1.1
  have hO := hopt.1
  have hW := isWheel_of_odd hO
  have hne := wh_ne_nil hW
  have hn6 : 6 ≤ cl.length := hW.2.1
  have hYd : ∀ v ∈ cl, v ∉ Y := hW.2.2.2.2.1
  obtain ⟨y0, hy0⟩ := hW.2.2.1
  have hrY : ∀ t, rim cl y0 t ∉ Y := fun t => hYd _ (rim_mem hne y0 t)
  have hswp : ∀ x y, SameWheelParity G cl Y (rim cl y0 x) (rim cl y0 y) ↔
      ecnt G (yf Y) (rim cl y0) 0 x % 2 = ecnt G (yf Y) (rim cl y0) 0 y % 2 :=
    fun x y => swp_iff' hB hW y0 x y
  have hpm : ∀ t, ecnt G (yf Y) (rim cl y0) 0 (t + cl.length) % 2 =
      ecnt G (yf Y) (rim cl y0) 0 t % 2 := fun t => by
    rw [pot_mod hB hW y0, pot_mod hB hW y0 t, Nat.add_mod_right]
  have hmem : ∀ a, a ∈ cl → ∃ x, rim cl y0 x = a := fun a ha => by
    obtain ⟨x, -, hx⟩ := (mem_iff_rim y0).mp ha; exact ⟨x, hx⟩
  by_contra hno
  obtain ⟨s, k, hs, hk, hkn, hseg, hpre, hpost⟩ := odd_seg_of hO y0
  have hZ := z_conn hG hno hy0 (hseg 0 (Nat.zero_le _))
  have hu0Z : rim cl y0 (s + cl.length - 1) ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} :=
    ⟨hrY _, hpre⟩
  have hw0Z : rim cl y0 (s + k + 1) ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} := ⟨hrY _, hpost⟩
  obtain ⟨wk, m, hw0, hwm, hwZ, hwadj⟩ := walk_of_conn hZ hu0Z hw0Z
  have hopp0 : ¬ SameWheelParity G cl Y (rim cl y0 (s + cl.length - 1)) (rim cl y0 (s + k + 1)) := by
    rw [hswp]
    have e1 := pot_nc (G := G) (Y := Y) y0 (s + cl.length - 1) (Or.inl hpre)
    rw [show s + cl.length - 1 + 1 = s + cl.length by omega] at e1
    have e2 := ecnt_split G (yf Y) (rim cl y0) (Nat.zero_le (s + cl.length))
      (show s + cl.length ≤ s + cl.length + k by omega)
    have e3 : ecnt G (yf Y) (rim cl y0) (s + cl.length) (s + cl.length + k) = k := by
      rw [ecnt_run (s + cl.length) (s + cl.length + k) (by omega) (fun r h1 h2 => by
        refine xc_of (hrY r) ?_
        rw [show r = (s + (r - s - cl.length)) + cl.length by omega, rim_per]
        exact hseg _ (by omega))]
      omega
    have e4 := pot_nc (G := G) (Y := Y) y0 (s + cl.length + k) (Or.inr (by
      rw [show s + cl.length + k + 1 = s + k + 1 + cl.length by omega, rim_per]; exact hpost))
    have e5 := hpm (s + k + 1)
    rw [show s + k + 1 + cl.length = s + cl.length + k + 1 by omega, e4, e2, e3, e1] at e5
    obtain ⟨w, hw⟩ := id hk
    omega
  have hadjP : ∀ a b, a ∈ cl → b ∈ cl → a ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} →
      b ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} → G.Adj a b → SameWheelParity G cl Y a b := by
    intro a b ha hb haZ hbZ hab
    obtain ⟨x, rfl⟩ := hmem a ha
    obtain ⟨y, rfl⟩ := hmem b hb
    rcases rim_adj_cases hW.1 y0 hab with h | h
    · rw [h, hswp, pot_nc y0 x (Or.inl haZ.2)]
    · rw [h, hswp, pot_nc y0 y (Or.inl hbZ.2)]
  have hrefl : ∀ a, a ∈ cl → SameWheelParity G cl Y a a := fun a ha => by
    obtain ⟨x, rfl⟩ := hmem a ha; rw [hswp]
  obtain ⟨i, dd, hidd, hdd, hiR, hdR, hnP, hint⟩ := find_pair (G := G)
    (Z := {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y}) (R := {v | v ∈ cl})
    (SameWheelParity G cl Y) hrefl
    (fun a b c ha hb hc hac => by
      obtain ⟨x, rfl⟩ := hmem a ha
      obtain ⟨y, rfl⟩ := hmem b hb
      obtain ⟨z, rfl⟩ := hmem c hc
      rw [hswp] at hac ⊢; rw [hswp]; omega)
    hadjP wk m hwZ hwadj (by rw [hw0]; exact rim_mem hne _ _) (by rw [hwm]; exact rim_mem hne _ _)
    (by rw [hw0, hwm]; exact hopp0)
  have hiR' : wk i ∈ cl := hiR
  have hdR' : wk (i + dd) ∈ cl := hdR
  set F : Set V := {z | ∃ t, i + 1 ≤ t ∧ t ≤ i + dd - 1 ∧ wk t = z} with hF
  have hFC : ∀ f ∈ F, f ∉ cl := by
    rintro f ⟨t, h1, h2, rfl⟩; exact hint t (by omega) (by omega)
  have hFZ : ∀ f ∈ F, f ∈ {z | z ∉ Y ∧ ¬ IsCompleteTo G z Y} := by
    rintro f ⟨t, h1, h2, rfl⟩; exact hwZ t (by omega)
  have hFc : IsConnectedSet G F :=
    seg_conn (fun t h1 h2 => hwadj t (by omega))
  have hF1 : wk (i + 1) ∈ F := ⟨i + 1, le_rfl, by omega, rfl⟩
  have hF2 : wk (i + dd - 1) ∈ F := ⟨i + dd - 1, by omega, le_rfl, rfl⟩
  have hadj1 : G.Adj (wk (i + 1)) (wk i) := (hwadj i (by omega)).symm
  have hadj2 : G.Adj (wk (i + dd - 1)) (wk (i + dd)) := by
    have := hwadj (i + dd - 1) (by omega)
    rwa [show i + dd - 1 + 1 = i + dd by omega] at this
  have hneq : wk i ≠ wk (i + dd) := fun h => hnP (h ▸ hrefl _ hiR')
  have hnadj : ¬ G.Adj (wk i) (wk (i + dd)) := fun h =>
    hnP (hadjP _ _ hiR' hdR' (hwZ i (by omega)) (hwZ (i + dd) hidd) h)
  have h162 := SPGT.S16.crst_16_2 G hG cl Y hW F hFC (fun f hf => (hFZ f hf).1) hFc
    (fun f hf => (hFZ f hf).2)
    ⟨wk i, hiR', wk (i + dd), hdR', ⟨_, hF1, hadj1⟩, ⟨_, hF2, hadj2⟩, hnP⟩
    ⟨wk i, hiR', wk (i + dd), hdR', ⟨_, hF1, hadj1⟩, ⟨_, hF2, hadj2⟩, hneq, hnadj⟩
  rcases h162 with ⟨v, hvF, hWv⟩ | ⟨v, hvF, h4, kk, hkk, hr0, hr1, hpar⟩ |
      ⟨kk, hkk, hr0, hr1, f, hf, hfF, p1, p3, hp1, hp3, hPf, hfar⟩
  · 
    have hvC := hFC v hvF
    obtain ⟨hvY, hvc⟩ := hFZ v hvF
    obtain ⟨a, b, ha, hb, ca, ca1, cb, cb1, n1, n2, n3, n4, n5, n6, hnab⟩ := wheel_four hWv y0
    rw [complete_insert] at ca ca1 cb cb1
    have hcl := fun t => rim_mem hne y0 t
    have ea := pot_c y0 a hrY ca.2 ca1.2
    have eb := pot_c y0 b hrY cb.2 cb1.2
    have c1 := hclaim v hvC hvY hvc _ (hcl a) _ (hcl b) ca.1.symm cb.1.symm n1 hnab
    rw [hswp] at c1
    by_cases hab' : G.Adj (rim cl y0 a) (rim cl y0 (b + 1))
    · by_cases hba' : G.Adj (rim cl y0 (a + 1)) (rim cl y0 b)
      · exfalso
        rcases rim_adj_cases hW.1 y0 hab' with h | h
        · exact n4 h.symm
        rcases rim_adj_cases hW.1 y0 hba' with h' | h'
        · have hc := rimHole_of_isHole hW.1 y0
          have i1 := hc.inj _ _ h'
          have i2 := hc.inj _ _ h
          have : (b + 1 + 1) % cl.length = (a + 1 + 1 + 1 + 1) % cl.length :=
            Nat.ModEq.add_right 2 i1
          have i3 : a % cl.length = (a + 4) % cl.length := by
            rw [i2]; simpa [Nat.add_assoc] using this
          have := (Nat.modEq_iff_dvd' (by omega)).mp i3
          rw [show a + 4 - a = 4 by omega] at this
          have := Nat.le_of_dvd (by norm_num) this
          omega
        · exact n4 h'
      · have c2 := hclaim v hvC hvY hvc _ (hcl (a + 1)) _ (hcl b) ca1.1.symm cb.1.symm n3 hba'
        rw [hswp] at c2; omega
    · have c2 := hclaim v hvC hvY hvc _ (hcl a) _ (hcl (b + 1)) ca.1.symm cb1.1.symm n2 hab'
      rw [hswp] at c2; omega
  · 
    have hvC := hFC v hvF
    obtain ⟨hvY, hvc⟩ := hFZ v hvF
    rw [rec_iff hne y0, complete_insert, complete_insert] at hr0 hr1
    have hcyc : ∀ t, cyc cl kk t = some (rim cl y0 (kk + t)) := cyc_eq_rim hne y0 kk
    obtain ⟨u, hu, hvu, hu1, hu2, hu3⟩ : ∃ u ∈ cl, G.Adj v u ∧ u ≠ rim cl y0 kk ∧
        u ≠ rim cl y0 (kk + 1) ∧ u ≠ rim cl y0 (kk + 2) := by
      by_contra hall
      push Not at hall
      have hsub : {u | u ∈ cl ∧ G.Adj v u} ⊆
          (({rim cl y0 kk, rim cl y0 (kk + 1), rim cl y0 (kk + 2)} : Finset V) : Set V) := by
        rintro u ⟨hu, hvu⟩
        by_cases e1 : u = rim cl y0 kk
        · simp [e1]
        by_cases e2 : u = rim cl y0 (kk + 1)
        · simp [e2]
        simp [hall u hu hvu e1 e2]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at this
      have := Finset.card_le_three (a := rim cl y0 kk) (b := rim cl y0 (kk + 1))
        (c := rim cl y0 (kk + 2))
      omega
    have c1 := hpar (rim cl y0 kk) (by rw [hcyc, Nat.add_zero]) u hu hvu
      (by rw [hcyc]; exact fun h => hu1 (Option.some_inj.mp h).symm)
      (by rw [hcyc]; exact fun h => hu2 (Option.some_inj.mp h).symm)
      (by rw [hcyc]; exact fun h => hu3 (Option.some_inj.mp h).symm)
    obtain ⟨x, rfl⟩ := hmem u hu
    have hnad : ¬ G.Adj (rim cl y0 x) (rim cl y0 (kk + 1)) := by
      intro h
      rcases rim_adj_cases hW.1 y0 h with h' | h'
      · exact hu1 (rim_inj_succ hW.1 y0 h').symm
      · exact hu3 h'
    have c2 := hclaim v hvC hvY hvc _ hu _ (rim_mem hne y0 (kk + 1)) hvu hr0.2.1.symm hu2 hnad
    rw [hswp] at c1 c2
    have e := pot_c y0 kk hrY hr0.1.2 hr0.2.2
    omega
  · 
    have hcyc : ∀ t, cyc cl kk t = some (rim cl y0 (kk + t)) := cyc_eq_rim hne y0 kk
    rw [hcyc] at hp1 hp3
    cases Option.some_inj.mp hp1
    cases Option.some_inj.mp hp3
    rw [rec_iff hne y0] at hr0 hr1
    exact reroute hB hO (fun cl' h => (hopt.2 cl' Y h).2 rfl) y0 kk hr0.1 hr0.2 hr1.2 f hf
      (fun x hx => hFC x (hfF x hx)) (fun x hx => (hFZ x (hfF x hx)).1)
      (fun x hx => (hFZ x (hfF x hx)).2) hPf
      (fun x hx t h3 ht => hfar x hx t h3 ht _ (hcyc t))
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.S16
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (hclaim : ∀ v, v ∉ cl → v ∉ Y → ¬ IsCompleteTo G v Y → ∀ u ∈ cl, ∀ w ∈ cl,
      G.Adj v u → G.Adj v w → u ≠ w → ¬ G.Adj u w → SameWheelParity G cl Y u w) :
    AdmitsBalancedSkewPartition G :=
  SPGT.S16.L.bsp_proof G hG cl Y hopt hclaim
