-- Prove2me | solution 2 for SPGT.S16.optimal_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:10:35.641744+00:00
-- url     : https://prove2.me/submissions/23c25095-8820-4f3e-94d9-a15a10881ea6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_f9.hex_ca.Thm_SPGT_Tools_lemma_2_10
import Theorems.hex_a6.hex_62.Thm_SPGT_S16_crst_16_1b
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
theorem caseA [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hB : IsBerge G) {cl : List V}
    {Y : Set V} (hO : IsOddWheel G cl Y)
    (hopt2 : ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' → Y'.ncard ≤ Y.ncard)
    {v : V} (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    {x y : ℕ} (hvx : G.Adj v (rim cl v x)) (hvy : G.Adj v (rim cl v y))
    (hxy : rim cl v x ≠ rim cl v y) (hnxy : ¬ G.Adj (rim cl v x) (rim cl v y))
    {s k : ℕ} (hk : Odd k) (hkn : k + 2 ≤ cl.length)
    (hseg : ∀ t, t ≤ k → IsCompleteTo G (rim cl v (s + t)) (insert v Y))
    (hpre : ¬ IsCompleteTo G (rim cl v (s + cl.length - 1)) (insert v Y))
    (hpost : ¬ IsCompleteTo G (rim cl v (s + k + 1)) (insert v Y)) : False := by
  have hW := isWheel_of_odd hO
  have hc := wh_rimHole hW v
  have hne := wh_ne_nil hW
  have h6 : 6 ≤ cl.length := hO.2.1
  have hYne : Y.Nonempty := hO.2.2.1
  have hYd : ∀ z ∈ cl, z ∉ Y := hO.2.2.2.2.1
  have hmem : ∀ t, rim cl v t ∈ cl := rim_mem hne v
  have hnotX : ∀ t, rim cl v t ∉ insert v Y := by
    intro t h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact hvC (h ▸ hmem t)
    · exact hYd _ (hmem t) h
  obtain ⟨y0, hy0, hvy0⟩ : ∃ y0 ∈ Y, ¬ G.Adj v y0 := by
    by_contra hh; push Not at hh; exact hvc hh
  have hconnX : IsConnectedSet Gᶜ (insert v Y) :=
    conn_insert hO.2.2.2.1 hy0 ((SimpleGraph.compl_adj G v y0).mpr
      ⟨fun h => hvY (h ▸ hy0), hvy0⟩)
  have hper : ∀ t, rim cl v (t + cl.length) = rim cl v t := rim_per cl v
  have hnodisj : ∀ i j, i < cl.length → i + 2 ≤ j → j + 2 ≤ i + cl.length →
      IsCompleteTo G (rim cl v i) (insert v Y) → IsCompleteTo G (rim cl v (i + 1)) (insert v Y) →
      IsCompleteTo G (rim cl v j) (insert v Y) → IsCompleteTo G (rim cl v (j + 1)) (insert v Y) →
      False := by
    intro i j hi hij hji h1 h2 h3 h4
    have hOW : IsOddWheel G cl (insert v Y) :=
      isOddWheel_mk hO.1 h6 (Set.insert_nonempty v Y) hconnX (fun z hz hz' => by
        obtain ⟨t, -, rfl⟩ := (mem_iff_rim v).mp hz; exact hnotX t hz') v i j hi hij hji h1 h2 h3 h4
        s k hk hkn hseg hpre hpost
    have := hopt2 _ _ hOW
    rw [Set.ncard_insert_of_notMem hvY (Set.toFinite Y)] at this
    omega
  have hk1 : k = 1 := by
    by_contra hk1
    have hk3 : 3 ≤ k := by rcases hk with ⟨r, hr⟩; omega
    have hpos : 0 < cl.length := by omega
    exact hnodisj (s % cl.length) (s % cl.length + 2) (Nat.mod_lt _ hpos) (by omega)
      (by have := Nat.mod_lt s hpos; omega)
      (by rw [rim_mod]; simpa using hseg 0 (by omega))
      (by rw [rim_add_mod]; exact hseg 1 (by omega))
      (by rw [rim_add_mod]; exact hseg 2 (by omega))
      (by rw [Nat.add_assoc, rim_add_mod]; exact hseg 3 (by omega))
  subst hk1
  have hcs : IsCompleteTo G (rim cl v s) (insert v Y) := by simpa using hseg 0 (by omega)
  have hcs1 : IsCompleteTo G (rim cl v (s + 1)) (insert v Y) := hseg 1 le_rfl
  have hpos : 0 < cl.length := by omega
  have hother : ∀ j, 2 ≤ j → j + 1 ≤ cl.length →
      ¬ IsCompleteTo G (rim cl v (s + j)) (insert v Y) := by
    intro j hj1 hj2 hcj
    by_cases hj2' : j = 2
    · subst hj2'; exact hpost hcj
    by_cases hjn : j + 1 = cl.length
    · exact hpre (by rw [show s + cl.length - 1 = s + j by omega]; exact hcj)
    have hac : AC G (yf (insert v Y)) := ac_of_conn (Set.insert_nonempty v Y) hconnX
    have hcX : ∀ t, rim cl v t ∉ yf (insert v Y) := fun t => by rw [mem_yf]; exact hnotX t
    have xc : ∀ t, IsCompleteTo G (rim cl v t) (insert v Y) → XC G (yf (insert v Y)) (rim cl v t) :=
      fun t h => xc_of (hnotX t) h
    have e1 := h23 hB hac hc hcX (j - 1) (s + 1) (by omega) (xc _ hcs1)
      (xc _ (by rw [show s + 1 + (j - 1) = s + j by omega]; exact hcj))
      ⟨cl.length - 1, by omega, by omega,
        xc _ (by rw [show s + 1 + (cl.length - 1) = s + cl.length by omega, hper]; exact hcs)⟩
    have e2 := h23 hB hac hc hcX (cl.length - j) (s + j) (by omega) (xc _ hcj)
      (xc _ (by rw [show s + j + (cl.length - j) = s + cl.length by omega, hper]; exact hcs))
      ⟨cl.length - j + 1, by omega, by omega,
        xc _ (by rw [show s + j + (cl.length - j + 1) = (s + 1) + cl.length by omega, hper];
                 exact hcs1)⟩
    rw [show s + 1 + (j - 1) = s + j by omega] at e1
    rw [show s + j + (cl.length - j) = s + cl.length by omega] at e2
    have o1 := ecnt_one G (yf (insert v Y)) (rim cl v) ⟨xc _ hcs, xc _ hcs1⟩
    have sp1 := ecnt_split G (yf (insert v Y)) (rim cl v) (show s ≤ s + 1 by omega)
      (show s + 1 ≤ s + cl.length by omega)
    have sp2 := ecnt_split G (yf (insert v Y)) (rim cl v) (show s + 1 ≤ s + j by omega)
      (show s + j ≤ s + cl.length by omega)
    have z : ecnt G (yf (insert v Y)) (rim cl v) (s + 1) (s + cl.length) = 0 := by
      apply ecnt_zero
      intro r h1 h2 hh
      rw [xc_iff, xc_iff] at hh
      have hr1 := hh.1.2; have hr2 := hh.2.2
      by_cases hr : r = s + 1
      · subst hr; exact hpost hr2
      by_cases hr' : r + 1 = s + cl.length
      · exact hpre (by rw [show s + cl.length - 1 = r by omega]; exact hr1)
      exact hnodisj (s % cl.length) (s % cl.length + (r - s)) (Nat.mod_lt _ hpos) (by omega)
        (by have := Nat.mod_lt s hpos; omega)
        (by rw [rim_mod]; exact hcs) (by rw [rim_add_mod]; exact hcs1)
        (by rw [rim_add_mod, show s + (r - s) = r by omega]; exact hr1)
        (by rw [Nat.add_assoc, rim_add_mod, show s + (r - s + 1) = r + 1 by omega]; exact hr2)
    have hev : Even cl.length := hc.ihole.even hB.1
    rw [Nat.even_iff] at hev
    omega
  have hc' := hc.shift (s + 1)
  have hC := isHole_of_IHole hc'.ihole
  have hlen : ((List.range cl.length).map (fun t => rim cl v (s + 1 + t))).length = cl.length := by
    simp
  have hcomp : ∀ i a, ((List.range cl.length).map (fun t => rim cl v (s + 1 + t)))[i]? = some a →
      (IsCompleteTo G a (insert v Y) ↔ i = 0 ∨ i + 1 = cl.length) := by
    intro i a ha
    obtain ⟨hi, rfl⟩ := getElem?_range_map _ _ _ _ ha
    constructor
    · intro hca
      by_contra hh; push Not at hh
      exact hother (i + 1) (by omega) (by omega) (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hca)
    · rintro (h | h)
      · subst h; simpa using hcs1
      · rw [show s + 1 + i = s + cl.length by omega, hper]; exact hcs
  have hCX : ∀ a ∈ (List.range cl.length).map (fun t => rim cl v (s + 1 + t)), a ∉ insert v Y := by
    intro a ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    exact hnotX _
  have hout := SPGT.Tools.lemma_2_10 G hB (insert v Y) hconnX _ hC (by rw [hlen]; omega) hCX
    (by rw [hlen]; exact hcomp)
  rw [hlen] at hout
  obtain ⟨i0, j0, hi0, hj0, ci, ci1, cj, cj1, n1, n2, n3, n4, n5, n6, nadj⟩ := wheel_four hW v
  have hι := fun t => rot_idx hc (s + 1) t
  rcases hout with ⟨z, hzX, hz⟩ | ⟨a, haX, b, hbX, hab, hpa, hpb⟩
  · 
    have key : ∀ t1 t2, G.Adj z (rim cl v t1) → G.Adj z (rim cl v t2) →
        rim cl v t1 ≠ rim cl v t2 → ¬ G.Adj (rim cl v t1) (rim cl v t2) → False := by
      intro t1 t2 h1 h2 hne12 hna
      rw [pattern_rot hc (s + 1) z _ hz] at h1 h2
      have hd := rot_idx_inj hc (s + 1) hne12
      obtain ⟨l1, e1⟩ := hι t1
      obtain ⟨l2, e2⟩ := hι t2
      apply hna
      rw [← e1, ← e2, hc.adj_win (s + 1) l1 l2]
      omega
    rcases Set.mem_insert_iff.mp hzX with rfl | hzY
    · exact key x y hvx hvy hxy hnxy
    · exact key i0 j0 (G.adj_symm (ci z hzY)) (G.adj_symm (cj z hzY)) n1 nadj
  · 
    rw [hlen] at hpa hpb
    have hab' : a ≠ b := by
      rintro rfl
      have h1 := (hpa 1 _ (getElem?_range_map_of_lt _ _ 1 (by omega))).mpr (by omega)
      have h2 := (hpb 1 _ (getElem?_range_map_of_lt _ _ 1 (by omega))).mp h1
      omega
    have key : ∀ z (Q : ℕ → Prop), z ∈ Y →
        (∀ i a, ((List.range cl.length).map (fun t => rim cl v (s + 1 + t)))[i]? = some a →
          (G.Adj z a ↔ Q i)) →
        (∀ l1 l2 l3 l4, Q l1 → Q l2 → Q l3 → Q l4 → l1 ≠ l2 → l1 ≠ l3 → l1 ≠ l4 → l2 ≠ l3 →
          l2 ≠ l4 → l3 ≠ l4 → False) → False := by
      intro z Q hzY hz hQ
      have q := fun t (h : G.Adj z (rim cl v t)) => (pattern_rot hc (s + 1) z Q hz t).mp h
      exact hQ _ _ _ _ (q _ (G.adj_symm (ci z hzY))) (q _ (G.adj_symm (ci1 z hzY)))
        (q _ (G.adj_symm (cj z hzY))) (q _ (G.adj_symm (cj1 z hzY)))
        (rot_idx_inj hc _ n5) (rot_idx_inj hc _ n1) (rot_idx_inj hc _ n2)
        (rot_idx_inj hc _ n3) (rot_idx_inj hc _ n4) (rot_idx_inj hc _ n6)
    have haY : a ∈ Y ∨ b ∈ Y := by
      rcases Set.mem_insert_iff.mp haX with h | h
      · rcases Set.mem_insert_iff.mp hbX with h' | h'
        · exact absurd (h.trans h'.symm) hab'
        · exact Or.inr h'
      · exact Or.inl h
    rcases haY with hy | hy
    · exact key a _ hy hpa (by intro l1 l2 l3 l4; omega)
    · exact key b _ hy hpb (by intro l1 l2 l3 l4; omega)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem line_hole {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    (hvc : ∀ t, v ≠ c t) {p q : ℕ} (hpq : p + 2 ≤ q) (hqn : q + 2 ≤ p + n)
    (hp : G.Adj v (c p)) (hq : G.Adj v (c q)) (hmid : ∀ r, p < r → r < q → ¬ G.Adj v (c r)) :
    IHole G (fun r => if r = 0 then v else c (p + r - 1)) (q - p + 2) := by
  have hvn : ∀ j, j < q - p + 1 → (G.Adj v (c (p + j)) ↔ j = 0 ∨ j = q - p) := by
    intro j hj
    constructor
    · intro h
      by_contra hh
      push Not at hh
      exact hmid (p + j) (by omega) (by omega) h
    · rintro (h | h)
      · subst h; simpa using hp
      · rw [show p + j = q by omega]; exact hq
  refine ⟨by omega, fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp at he; exact absurd he (hvc _)
    · simp at he; exact absurd he.symm (hvc _)
    · simp only [Nat.add_one_ne_zero, if_false, show ∀ a, p + (a + 1) - 1 = p + a from
        fun a => by omega] at he
      have := hc.inj_win p (x := i) (y := j) (by omega) (by omega) he
      omega
  · rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [Nat.add_one_ne_zero, if_true, if_false, show ∀ a, p + (a + 1) - 1 = p + a from
        fun a => by omega]
      rw [hvn j (by omega)]; simp only [true_and, false_and, false_or, or_false, Nat.zero_add]
      constructor <;> intro h <;> omega
    · simp only [Nat.add_one_ne_zero, if_true, if_false, show ∀ a, p + (a + 1) - 1 = p + a from
        fun a => by omega]
      rw [SimpleGraph.adj_comm, hvn i (by omega)]
      simp only [true_and, false_and, false_or, Nat.zero_add]
      constructor <;> intro h <;> omega
    · simp only [Nat.add_one_ne_zero, if_false, show ∀ a, p + (a + 1) - 1 = p + a from
        fun a => by omega]
      rw [hc.adj_win p (x := i) (y := j) (by omega) (by omega)]
      simp only [false_and, or_false]
      constructor <;> intro h <;> omega
theorem caseB [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hB : IsBerge G) {cl : List V}
    {Y : Set V} (hO : IsOddWheel G cl Y)
    (hopt3 : ∀ (cl' : List V), IsOddWheel G cl' Y →
      arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y 0 cl'.length)
    {v : V} (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    {x y : ℕ} (hvx : G.Adj v (rim cl v x)) (hvy : G.Adj v (rim cl v y))
    (hxy : rim cl v x ≠ rim cl v y) (hnxy : ¬ G.Adj (rim cl v x) (rim cl v y))
    (hfirst : ∀ p q, p ≤ q → q < p + cl.length → q + 2 ≤ p + cl.length →
      G.Adj v (rim cl v p) → G.Adj v (rim cl v q) →
      ¬ SameWheelParity G cl Y (rim cl v p) (rim cl v q) →
      ∃ t, t < q - p ∧ IsCompleteTo G (rim cl v (p + t)) (insert v Y) ∧
        IsCompleteTo G (rim cl v (p + t + 1)) (insert v Y))
    (hnsw : ¬ SameWheelParity G cl Y (rim cl v x) (rim cl v y))
    (hnoodd : ¬ ∃ s k, Odd k ∧ k + 2 ≤ cl.length ∧
      (∀ t, t ≤ k → IsCompleteTo G (rim cl v (s + t)) (insert v Y)) ∧
      ¬ IsCompleteTo G (rim cl v (s + cl.length - 1)) (insert v Y) ∧
      ¬ IsCompleteTo G (rim cl v (s + k + 1)) (insert v Y)) : False := by
  classical
  have hW := isWheel_of_odd hO
  have hc := wh_rimHole hW v
  have hne := wh_ne_nil hW
  have h6 : 6 ≤ cl.length := hO.2.1
  have hpos : 0 < cl.length := by omega
  have hYne : Y.Nonempty := hO.2.2.1
  have hYd : ∀ z ∈ cl, z ∉ Y := hO.2.2.2.2.1
  have hmem : ∀ t, rim cl v t ∈ cl := rim_mem hne v
  have hvne : ∀ t, v ≠ rim cl v t := fun t h => hvC (h ▸ hmem t)
  have hper : ∀ t, rim cl v (t + cl.length) = rim cl v t := rim_per cl v
  have hnotX : ∀ t, rim cl v t ∉ insert v Y := by
    intro t h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact hvne t h.symm
    · exact hYd _ (hmem t) h
  have hXc : ∀ r, XC G (yf (insert v Y)) (rim cl v r) ↔
      XC G (yf Y) (rim cl v r) ∧ G.Adj v (rim cl v r) := by
    intro r
    rw [xc_iff, xc_iff, complete_insert]
    have h1 := hnotX r
    have h2 := hYd _ (hmem r)
    constructor
    · rintro ⟨-, ha, hb⟩; exact ⟨⟨h2, hb⟩, G.adj_symm ha⟩
    · rintro ⟨⟨-, hb⟩, ha⟩; exact ⟨h1, G.adj_symm ha, hb⟩
  have cX : ∀ r, IsCompleteTo G (rim cl v r) (insert v Y) ↔ XC G (yf (insert v Y)) (rim cl v r) :=
    fun r => by rw [xc_iff]; exact ⟨fun h => ⟨hnotX r, h⟩, fun h => h.2⟩
  have cY : ∀ r, IsCompleteTo G (rim cl v r) Y ↔ XC G (yf Y) (rim cl v r) :=
    fun r => by rw [xc_iff]; exact ⟨fun h => ⟨hYd _ (hmem r), h⟩, fun h => h.2⟩
  have hnext := hnext_of hc hvx hvy hxy hnxy
  have hA : ¬ ∀ p q s t, p ≤ s → s ≤ t → t ≤ q → p + 2 ≤ q → q + 2 ≤ p + cl.length →
      G.Adj v (rim cl v p) → G.Adj v (rim cl v q) → (∀ r, p < r → r < q → ¬ G.Adj v (rim cl v r)) →
      (∀ r, s ≤ r → r ≤ t → XC G (yf Y) (rim cl v r)) → (s = p ∨ ¬ XC G (yf Y) (rim cl v (s - 1))) →
      (t = q ∨ ¬ XC G (yf Y) (rim cl v (t + 1))) → Even (t - s) := by
    intro hA
    obtain ⟨s0, k, hs0, hk, hkn, hseg, hspre, hspost⟩ := odd_seg_of hO v
    have hS : ∀ r, s0 + cl.length ≤ r → r ≤ s0 + cl.length + k → XC G (yf Y) (rim cl v r) := by
      intro r h1 h2
      rw [show r = (r - cl.length) + cl.length by omega, hper, ← cY,
        show r - cl.length = s0 + (r - cl.length - s0) by omega]
      exact hseg _ (by omega)
    have hpre' : ¬ XC G (yf Y) (rim cl v (s0 + cl.length - 1)) := fun h => hspre ((cY _).mpr h)
    have hpost' : ¬ XC G (yf Y) (rim cl v (s0 + cl.length + k + 1)) := by
      rw [show s0 + cl.length + k + 1 = (s0 + k + 1) + cl.length by omega, hper, ← cY]; exact hspost
    have e1 := scan hc.per hpos hXc ⟨x, hvx⟩ hnext hA (s0 + cl.length) k (by omega) hS hpre' hpost'
    have hnX : ∀ r, ¬ XC G (yf Y) (rim cl v r) → ¬ XC G (yf (insert v Y)) (rim cl v r) :=
      fun r h h' => h ((hXc r).mp h').1
    have e2 := run_parity (G := G) (X := yf (insert v Y)) (c := rim cl v) (k + 2)
      (s0 + cl.length - 1) (s0 + cl.length + k + 1) (by omega) (by omega) (hnX _ hpre') (hnX _ hpost')
      (by
        intro s t h1 h2 h3 hrun hs ht
        by_contra hodd
        apply hnoodd
        refine ⟨s, t - s, Nat.not_even_iff_odd.mp hodd, by omega, fun r hr => ?_, ?_, ?_⟩
        · rw [cX]; exact hrun (s + r) (by omega) (by omega)
        · rw [cX, show s + cl.length - 1 = (s - 1) + cl.length by omega, hper]; exact hs
        · rw [cX, show s + (t - s) + 1 = t + 1 by omega]; exact ht)
    have z1 : ecnt G (yf (insert v Y)) (rim cl v) (s0 + cl.length - 1) (s0 + cl.length) = 0 := by
      apply ecnt_zero; intro r h1 h2 hh
      have : r = s0 + cl.length - 1 := by omega
      subst this; exact hnX _ hpre' hh.1
    have z2 : ecnt G (yf (insert v Y)) (rim cl v) (s0 + cl.length + k)
        (s0 + cl.length + k + 1) = 0 := by
      apply ecnt_zero; intro r h1 h2 hh
      have : r = s0 + cl.length + k := by omega
      subst this; exact hnX _ hpost' hh.2
    rw [ecnt_split _ _ _ (show s0 + cl.length - 1 ≤ s0 + cl.length by omega)
      (show s0 + cl.length ≤ s0 + cl.length + k + 1 by omega),
      ecnt_split _ _ _ (show s0 + cl.length ≤ s0 + cl.length + k by omega)
      (show s0 + cl.length + k ≤ s0 + cl.length + k + 1 by omega), z1, z2] at e2
    rcases e2 with ⟨w, hw⟩
    rcases hk with ⟨w', hw'⟩
    omega
  push Not at hA
  obtain ⟨p, q, s, t, hps, hst, htq, hpq, hqn, hNp, hNq, hmid, hrun, hsb, htb, hodd⟩ := hA
  rw [Nat.not_even_iff_odd] at hodd
  have hts : s + 1 ≤ t := by obtain ⟨w', hw'⟩ := id hodd; omega
  have hswpq : SameWheelParity G cl Y (rim cl v p) (rim cl v q) := by
    by_contra hns
    obtain ⟨r, hr, h1, h2⟩ := hfirst p q (by omega) (by omega) (by omega) hNp hNq hns
    have n1 := ((hXc _).mp ((cX _).mp h1)).2
    have n2 := ((hXc _).mp ((cX _).mp h2)).2
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hq1 : p + 0 + 1 = q
      · omega
      · exact hmid (p + 0 + 1) (by omega) (by omega) n2
    · exact hmid (p + r) (by omega) (by omega) n1
  have hEq := (swp_iff_arc hB hW v (show p ≤ q by omega)).mp hswpq
  have hrunE := ecnt_run (G := G) (X := yf Y) (c := rim cl v) s t hst hrun
  have sp1 := ecnt_split G (yf Y) (rim cl v) hps (show s ≤ q by omega)
  have sp2 := ecnt_split G (yf Y) (rim cl v) hst htq
  obtain ⟨e, hpe, heq, hsep, he1, he2⟩ : ∃ e, p ≤ e ∧ e + 1 ≤ q ∧ (e + 2 ≤ s ∨ t + 1 ≤ e) ∧
      XC G (yf Y) (rim cl v e) ∧ XC G (yf Y) (rim cl v (e + 1)) := by
    obtain ⟨w, hw⟩ := id hodd
    have key : (ecnt G (yf Y) (rim cl v) p s + ecnt G (yf Y) (rim cl v) t q) % 2 = 1 := by
      omega
    rcases Nat.even_or_odd (ecnt G (yf Y) (rim cl v) p s) with hev | hod
    · have : ecnt G (yf Y) (rim cl v) t q % 2 = 1 := by
        rcases hev with ⟨w2, hw2⟩; omega
      obtain ⟨e, h1, h2, h3, h4⟩ := ecnt_pos G (yf Y) (rim cl v) this
      refine ⟨e, by omega, by omega, Or.inr ?_, h3, h4⟩
      by_contra hh
      have : e = t := by omega
      subst this
      rcases htb with h | h
      · omega
      · exact h h4
    · obtain ⟨e, h1, h2, h3, h4⟩ := ecnt_pos G (yf Y) (rim cl v) (Nat.odd_iff.mp hod)
      refine ⟨e, h1, by omega, Or.inl ?_, h3, h4⟩
      by_contra hh
      have : e + 1 = s := by omega
      rcases hsb with h | h
      · omega
      · exact h (by rw [show s - 1 = e by omega]; exact h3)
  have hIH := line_hole hc hvne hpq hqn hNp hNq hmid
  set h : ℕ → V := fun r => if r = 0 then v else rim cl v (p + r - 1) with hh
  have hh0 : h 0 = v := by simp [hh]
  have hhr : ∀ r, 1 ≤ r → h r = rim cl v (p + r - 1) := by
    intro r hr; simp only [hh]; rw [if_neg (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, m = q - p + 2 := ⟨_, rfl⟩
  rw [← hm] at hIH
  have hmpos : 0 < m := by omega
  have hHl : IsHole G ((List.range m).map h) := isHole_of_IHole hIH
  have hlen : ((List.range m).map h).length = m := by simp
  have hrimH : ∀ r, rim ((List.range m).map h) v r = h (r % m) := fun r =>
    rim_range_map h m v r hmpos
  have hm6 : 6 ≤ m := by
    have hev := hIH.even hB.1
    rcases hev with ⟨w, hw⟩
    obtain ⟨w', hw'⟩ := id hodd
    rcases hsep with h1 | h1 <;> omega
  have hYdH : ∀ z ∈ (List.range m).map h, z ∉ Y := by
    intro z hz
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hz
    by_cases hr : r = 0
    · rw [hr, hh0]; exact hvY
    · rw [hhr r (by omega)]; exact hYd _ (hmem _)
  have hHc : ∀ r, 1 ≤ r → r < m → rim ((List.range m).map h) v r = rim cl v (p + r - 1) := by
    intro r h1 h2; rw [hrimH, Nat.mod_eq_of_lt h2, hhr r h1]
  have cYc : ∀ r, XC G (yf Y) (rim cl v r) → IsCompleteTo G (rim cl v r) Y := fun r h => (cY r).mpr h
  have hOH : IsOddWheel G ((List.range m).map h) Y := by
    have seg_pre : ¬ IsCompleteTo G (rim ((List.range m).map h) v
        (s - p + 1 + ((List.range m).map h).length - 1)) Y := by
      rw [hlen, hrimH, show s - p + 1 + m - 1 = (s - p) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      by_cases hsp : s = p
      · rw [show s - p = 0 by omega, hh0]; exact hvc
      · rw [hhr _ (by omega), show p + (s - p) - 1 = s - 1 by omega, cY]
        rcases hsb with h1 | h1
        · exact absurd h1 hsp
        · exact h1
    have seg_post : ¬ IsCompleteTo G (rim ((List.range m).map h) v (s - p + 1 + (t - s) + 1)) Y := by
      rw [hrimH]
      by_cases htq' : t = q
      · rw [show s - p + 1 + (t - s) + 1 = m by omega, Nat.mod_self, hh0]; exact hvc
      · rw [Nat.mod_eq_of_lt (by omega), hhr _ (by omega),
          show p + (s - p + 1 + (t - s) + 1) - 1 = t + 1 by omega, cY]
        rcases htb with h1 | h1
        · exact absurd h1 htq'
        · exact h1
    have segc : ∀ r, r ≤ t - s → IsCompleteTo G (rim ((List.range m).map h) v (s - p + 1 + r)) Y := by
      intro r hr
      rw [hHc _ (by omega) (by omega), show p + (s - p + 1 + r) - 1 = s + r by omega]
      exact cYc _ (hrun _ (by omega) (by omega))
    have ec : ∀ r, p ≤ r → r ≤ q → XC G (yf Y) (rim cl v r) →
        IsCompleteTo G (rim ((List.range m).map h) v (r - p + 1)) Y := by
      intro r h1 h2 h3
      rw [hHc _ (by omega) (by omega), show p + (r - p + 1) - 1 = r by omega]; exact cYc _ h3
    have ec1 : ∀ r, p ≤ r → r + 1 ≤ q → XC G (yf Y) (rim cl v (r + 1)) →
        IsCompleteTo G (rim ((List.range m).map h) v (r - p + 1 + 1)) Y := by
      intro r h1 h2 h3
      rw [hHc _ (by omega) (by omega), show p + (r - p + 1 + 1) - 1 = r + 1 by omega]; exact cYc _ h3
    have hs1 : XC G (yf Y) (rim cl v (s + 1)) := hrun _ (by omega) (by omega)
    have hs0 : XC G (yf Y) (rim cl v s) := hrun _ le_rfl hst
    rcases hsep with h1 | h1
    · exact isOddWheel_mk hHl (by rw [hlen]; exact hm6) hYne hO.2.2.2.1 hYdH v (e - p + 1)
        (s - p + 1) (by rw [hlen, hm]; omega) (by omega) (by rw [hlen, hm]; omega)
        (ec e hpe (by omega) he1) (ec1 e hpe heq he2) (ec s hps (by omega) hs0)
        (ec1 s hps (by omega) hs1) (s - p + 1) (t - s) hodd (by rw [hlen, hm]; omega) segc seg_pre
        seg_post
    · exact isOddWheel_mk hHl (by rw [hlen]; exact hm6) hYne hO.2.2.2.1 hYdH v (s - p + 1)
        (e - p + 1) (by rw [hlen, hm]; omega) (by omega) (by rw [hlen, hm]; omega)
        (ec s hps (by omega) hs0) (ec1 s hps (by omega) hs1) (ec e hpe (by omega) he1)
        (ec1 e hpe heq he2) (s - p + 1) (t - s) hodd (by rw [hlen, hm]; omega) segc seg_pre seg_post
  have hneH : (List.range m).map h ≠ [] := by
    intro h'; have := congrArg List.length h'; rw [hlen] at this; simp at this; omega
  have cntH : arcCount G ((List.range m).map h) Y 0 ((List.range m).map h).length =
      ecnt G (yf Y) (rim cl v) p q := by
    rw [arcCount_eq hneH v hYdH, hlen, Nat.zero_add]
    have hvX : ¬ XC G (yf Y) v := fun hx => hvc (xc_iff.mp hx).2
    rw [ecnt_split G (yf Y) _ (show 0 ≤ 1 by omega) (show 1 ≤ m by omega),
      ecnt_split G (yf Y) _ (show 1 ≤ m - 1 by omega) (show m - 1 ≤ m by omega)]
    have z1 : ecnt G (yf Y) (rim ((List.range m).map h) v) 0 1 = 0 := by
      apply ecnt_zero; intro r h1 h2 hx
      have : r = 0 := by omega
      subst this; rw [hrimH, Nat.zero_mod, hh0] at hx; exact hvX hx.1
    have z2 : ecnt G (yf Y) (rim ((List.range m).map h) v) (m - 1) m = 0 := by
      apply ecnt_zero; intro r h1 h2 hx
      have : r + 1 = m := by omega
      rw [this, hrimH m, Nat.mod_self, hh0] at hx; exact hvX hx.2
    rw [z1, z2, Nat.zero_add, Nat.add_zero]
    have := ecnt_shift G (yf Y) (rim ((List.range m).map h) v) 1 0 (q - p)
    rw [Nat.add_zero, show 1 + (q - p) = m - 1 by omega] at this
    rw [← this]
    have := ecnt_shift G (yf Y) (rim cl v) p 0 (q - p)
    rw [Nat.add_zero, show p + (q - p) = q by omega] at this
    rw [← this]
    apply ecnt_congr
    intro r h1 h2
    show rim ((List.range m).map h) v (1 + r) = rim cl v (p + r)
    rw [hHc _ (by omega) (by omega), show p + (1 + r) - 1 = p + r by omega]
  have cntC : arcCount G cl Y 0 cl.length = ecnt G (yf Y) (rim cl v) p q +
      ecnt G (yf Y) (rim cl v) q (p + cl.length) := by
    rw [arcCount_eq hne v hYd, Nat.zero_add, ← ecnt_full hc.per p]
    exact ecnt_split _ _ _ (by omega) (by omega)
  have hpos1 : 1 ≤ ecnt G (yf Y) (rim cl v) q (p + cl.length) := by
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 < cl.length ∧ rim cl v x0 = rim cl v x :=
      ⟨x % cl.length, Nat.mod_lt _ hpos, rim_mod cl v x⟩
    obtain ⟨y0, hy0⟩ : ∃ y0, x0 ≤ y0 ∧ y0 < x0 + cl.length ∧ rim cl v y0 = rim cl v y := by
      by_cases hle : x0 ≤ y % cl.length
      · exact ⟨y % cl.length, hle, by have := Nat.mod_lt y hpos; omega, rim_mod cl v y⟩
      · exact ⟨y % cl.length + cl.length, by omega, by have := Nat.mod_lt y hpos; omega,
          by rw [hper, rim_mod]⟩
    have hy0n : y0 + 2 ≤ x0 + cl.length := by
      by_contra hlt
      apply hnxy
      rw [← hx0.2, ← hy0.2.2, hc.adj]
      right
      rw [show y0 + 1 = x0 + cl.length by omega, Nat.add_mod_right]
    obtain ⟨r, hr, h1, h2⟩ := hfirst x0 y0 hy0.1 hy0.2.1 hy0n (by rw [hx0.2]; exact hvx)
      (by rw [hy0.2.2]; exact hvy) (by rw [hx0.2, hy0.2.2]; exact hnsw)
    obtain ⟨hδ, hδe⟩ := rot_idx hc p (x0 + r)
    set δ := (x0 + r + cl.length - p % cl.length) % cl.length
    have hδe1 : rim cl v (p + δ + 1) = rim cl v (x0 + r + 1) := by
      have hm' := hc.inj _ _ hδe
      rw [← hc.mod (p + δ + 1), ← hc.mod (x0 + r + 1), Nat.add_mod, hm', ← Nat.add_mod]
    have a1 := (hXc _).mp ((cX _).mp (hδe ▸ h1))
    have a2 := (hXc _).mp ((cX _).mp (hδe1 ▸ h2))
    have hqδ : q ≤ p + δ := by
      by_contra hlt
      by_cases hδ0 : δ = 0
      · rw [hδ0, Nat.add_zero] at a2
        by_cases hq1 : p + 1 = q
        · omega
        · exact hmid (p + 1) (by omega) (by omega) a2.2
      · exact hmid (p + δ) (by omega) (by omega) a1.2
    rw [ecnt_split G (yf Y) (rim cl v) hqδ (show p + δ ≤ p + cl.length by omega),
      ecnt_split G (yf Y) (rim cl v) (show p + δ ≤ p + δ + 1 by omega)
        (show p + δ + 1 ≤ p + cl.length by omega),
      ecnt_one G (yf Y) (rim cl v) ⟨a1.1, a2.1⟩]
    omega
  have := hopt3 _ hOH
  rw [cntH, cntC] at this
  omega
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
theorem claim1_proof' {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (v : V) (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (u w : V)
    (hu : u ∈ cl) (hw : w ∈ cl) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) : SameWheelParity G cl Y u w := by
  have hB : IsBerge G := hG.1.1.1
  have hO := hopt.1
  have hW := isWheel_of_odd hO
  have hne := wh_ne_nil hW
  have hnd : cl.Nodup := hW.1.2.1
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  obtain ⟨x, hx, rfl⟩ := (mem_iff_rim v).mp hu
  obtain ⟨y, hy, rfl⟩ := (mem_iff_rim v).mp hw
  by_contra hns
  have h161 := SPGT.S16.crst_16_1b G hG cl Y hW v hvC hvY hvc
    ⟨_, hu, _, hw, hvu, hvw, hns⟩
  have hfirst : ∀ p q, p ≤ q → q < p + cl.length → q + 2 ≤ p + cl.length → G.Adj v (rim cl v p) →
      G.Adj v (rim cl v q) → ¬ SameWheelParity G cl Y (rim cl v p) (rim cl v q) →
      ∃ t, t < q - p ∧ IsCompleteTo G (rim cl v (p + t)) (insert v Y) ∧
        IsCompleteTo G (rim cl v (p + t + 1)) (insert v Y) := by
    intro p q hpq hq hq2 hp' hq' hns'
    have harc : (cl.idxOf (rim cl v q) + cl.length - cl.idxOf (rim cl v p)) % cl.length + 2 ≤
        cl.length := by
      rw [← rim_mod cl v p, ← rim_mod cl v q, idxOf_rim hnd v (Nat.mod_lt _ hpos),
        idxOf_rim hnd v (Nat.mod_lt _ hpos), sub_mod_eq hpq hq]; omega
    obtain ⟨t, ht, hrec⟩ := h161.1 _ (rim_mem hne v p) _ (rim_mem hne v q) hp' hq' hns' harc
    rw [← rim_mod cl v p, ← rim_mod cl v q, idxOf_rim hnd v (Nat.mod_lt _ hpos),
      idxOf_rim hnd v (Nat.mod_lt _ hpos), sub_mod_eq hpq hq] at ht
    rw [← rim_mod cl v p, idxOf_rim hnd v (Nat.mod_lt _ hpos), rec_iff hne v] at hrec
    rw [rim_add_mod, Nat.add_assoc, rim_add_mod] at hrec
    exact ⟨t, ht, hrec.1, by rw [Nat.add_assoc]; exact hrec.2⟩
  by_cases hseg : ∃ s k, Odd k ∧ k + 2 ≤ cl.length ∧
      (∀ t, t ≤ k → IsCompleteTo G (rim cl v (s + t)) (insert v Y)) ∧
      ¬ IsCompleteTo G (rim cl v (s + cl.length - 1)) (insert v Y) ∧
      ¬ IsCompleteTo G (rim cl v (s + k + 1)) (insert v Y)
  · obtain ⟨s, k, hk, hkn, hs, hpre, hpost⟩ := hseg
    exact caseA hB hO (fun cl' Y' h => (hopt.2 cl' Y' h).1) hvC hvY hvc hvu hvw huw hnadj hk hkn
      hs hpre hpost
  · exact caseB hB hO (fun cl' h => (hopt.2 cl' Y h).2 rfl) hvC hvY hvc hvu hvw huw hnadj hfirst
      hns hseg
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.S16
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (v : V) (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (u w : V)
    (hu : u ∈ cl) (hw : w ∈ cl) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) : SameWheelParity G cl Y u w :=
  SPGT.S16.L.claim1_proof' G hG cl Y hopt v hvC hvY hvc u w hu hw hvu hvw huw hnadj
