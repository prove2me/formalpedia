-- Prove2me | solution 1 for SPGT.Tools.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:03:03.390157+00:00
-- url     : https://prove2.me/submissions/cff31c7a-1289-4639-9e09-1064d5dc751b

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
namespace TB29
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
def rim (cl : List V) (d : V) (t : ℕ) : V := cl.getD (t % cl.length) d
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
end L
section GP
variable {V : Type*}
def GP (G : SimpleGraph V) (S N : Set V) (y0 : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u = y0 ∧ v ∈ N) ∨ (v = y0 ∧ u ∈ N) ∨
    (u ≠ y0 ∧ v ≠ y0 ∧ G.Adj u v ∧ u ∈ S ∧ v ∈ S))
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h.2 with h | h | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, h5, h4⟩)⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩
theorem GP_off {G : SimpleGraph V} {S N : Set V} {y0 u v : V} (hu : u ≠ y0) (hv : v ≠ y0)
    (huS : u ∈ S) (hvS : v ∈ S) : (GP G S N y0).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -, -⟩⟩
    · exact absurd h hu
    · exact absurd h hv
    · exact h
  · intro h; exact ⟨G.ne_of_adj h, Or.inr (Or.inr ⟨hu, hv, h, huS, hvS⟩)⟩
theorem GP_y0 {G : SimpleGraph V} {S N : Set V} {y0 v : V} (hv : v ≠ y0) :
    (GP G S N y0).Adj y0 v ↔ v ∈ N := by
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    · exact absurd h hv
    · exact absurd rfl h
  · intro h; exact ⟨fun e => hv e.symm, Or.inl ⟨rfl, h⟩⟩
theorem GP_iso {G : SimpleGraph V} {S N : Set V} {y0 u : V} (hu : u ≠ y0) (huS : u ∉ S)
    (huN : u ∉ N) (v : V) : ¬ (GP G S N y0).Adj u v := by
  rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, -, h, -⟩⟩
  · exact hu h
  · exact huN h
  · exact huS h
theorem GP_mem {G : SimpleGraph V} {S N : Set V} {y0 u v : V} (hNS : N ⊆ S)
    (h : (GP G S N y0).Adj u v) (hu : u ≠ y0) : u ∈ S := by
  by_contra huS
  exact GP_iso hu huS (fun h' => huS (hNS h')) v h
end GP
section AP
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem antipath_via {G : SimpleGraph V} {Z : Finset V} (hZ : AC G Z) {u v : V} (huZ : u ∉ Z)
    (hvZ : v ∉ Z) (huv : G.Adj u v) (hu : ∃ z ∈ Z, ¬ G.Adj u z) (hv : ∃ z ∈ Z, ¬ G.Adj v z) :
    ∃ L r, IP Gᶜ r L ∧ 2 ≤ L ∧ r 0 = u ∧ r L = v ∧ ∀ t, 0 < t → t < L → r t ∈ Z := by
  obtain ⟨z1, hz1, hn1⟩ := hu
  obtain ⟨z2, hz2, hn2⟩ := hv
  let T : Finset V := insert u (insert v Z)
  have hZT : Z ⊆ T := fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have huT : u ∈ T := Finset.mem_insert_self _ _
  have hvT : v ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have e1 : (Hgraph Gᶜ T).Adj u z1 :=
    ⟨(SimpleGraph.compl_adj G u z1).mpr ⟨fun h => huZ (h ▸ hz1), hn1⟩, huT, hZT hz1⟩
  have e2 : (Hgraph Gᶜ T).Adj z2 v :=
    ⟨(SimpleGraph.compl_adj G z2 v).mpr ⟨fun h => hvZ (h ▸ hz2), fun h => hn2 h.symm⟩,
      hZT hz2, hvT⟩
  have hr : (Hgraph Gᶜ T).Reachable u v :=
    (e1.reachable.trans (reach_mono Gᶜ hZT (hZ.2 z1 hz1 z2 hz2))).trans e2.reachable
  obtain ⟨L, r, hr, h0, hL, hT⟩ := exists_induced_path Gᶜ T huT hvT hr
  have hne : u ≠ v := G.ne_of_adj huv
  have hL2 : 2 ≤ L := by
    rcases Nat.lt_or_ge L 2 with h | h
    · exfalso
      interval_cases L
      · exact hne (h0.symm.trans hL)
      · have := (hr.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
        rw [h0, hL, SimpleGraph.compl_adj] at this
        exact this.2 huv
    · exact h
  refine ⟨L, r, hr, hL2, h0, hL, fun t ht0 htL => ?_⟩
  have hm := hT t htL.le
  rcases Finset.mem_insert.mp hm with h | h
  · exact absurd (hr.inj t 0 htL.le (by omega) (h.trans h0.symm)) (by omega)
  rcases Finset.mem_insert.mp h with h | h
  · exact absurd (hr.inj t L htL.le le_rfl (h.trans hL.symm)) (by omega)
  · exact h
theorem rim_odd_false {H : SimpleGraph V} (hB : NoOdd H) {c : ℕ → V} {m : ℕ}
    (h : RimHole H c m) (hm : Odd m) : False := by
  have := hB _ (isHole_of_IHole h.ihole)
  simp only [List.length_map, List.length_range] at this
  exact (Nat.not_even_iff_odd.mpr hm) this
end AP
theorem mod_ne {m t d : ℕ} (hd : 0 < d) (hdm : d < m) : (t + d) % m ≠ t % m := by
  intro h
  have := (Nat.modEq_iff_dvd' (Nat.le_add_right t d)).mp h.symm
  rw [Nat.add_sub_cancel_left] at this
  exact absurd (Nat.le_of_dvd hd this) (by omega)
section Core
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem ip_transfer {H1 H2 : SimpleGraph V} {q : ℕ → V} {l : ℕ} (h : IP H1 q l)
    (hag : ∀ i j, i ≤ l → j ≤ l → (H1.Adj (q i) (q j) ↔ H2.Adj (q i) (q j))) : IP H2 q l :=
  ⟨h.inj, fun i j hi hj => (hag i j hi hj).symm.trans (h.adj i j hi hj)⟩
theorem rim_transfer {H1 H2 : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : RimHole H1 c m)
    (hag : ∀ a b, H1.Adj (c a) (c b) ↔ H2.Adj (c a) (c b)) : RimHole H2 c m :=
  ⟨h.four, h.per, h.inj, fun a b => (hag a b).symm.trans (h.adj a b)⟩
theorem hole_parity {G : SimpleGraph V} (hB : NoOdd Gᶜ) {Y : Finset V} {a r : ℕ → V}
    {La L : ℕ} (ha : IP Gᶜ a La) (hr : IP Gᶜ r L) (hLa : 2 ≤ La) (hL : 2 ≤ L)
    (h0 : a 0 = r 0) (h1 : a La = r L) (haY : ∀ t, t ≤ La → a t ∉ Y)
    (hrY : ∀ t, 0 < t → t < L → r t ∈ Y)
    (hcomp : ∀ t, 0 < t → t < La → ∀ y ∈ Y, G.Adj (a t) y) : Even (La + L) := by
  have hR0 : IP Gᶜ (fun t => r (1 + t)) (L - 2) := by
    have := hr.sub 1 (L - 1) (by omega) (by omega)
    rwa [show L - 1 - 1 = L - 2 by omega] at this
  have hR := hR0.rev
  have hRY : ∀ j, j ≤ L - 2 → r (1 + (L - 2 - j)) ∈ Y := fun j hj => hrY _ (by omega) (by omega)
  have hole := hole_of_append (H := Gᶜ) ha hR
    (fun i j hi hj he => haY i hi (he ▸ hRY j hj))
    (fun i j hi hj => by
      by_cases hi0 : i = 0
      · subst hi0
        rw [h0, hr.adj 0 _ (by omega) (by omega)]
        constructor
        · intro hh; right; exact ⟨rfl, by omega⟩
        · rintro (⟨hh, -⟩ | ⟨-, hh⟩)
          · omega
          · left; omega
      by_cases hiL : i = La
      · subst hiL
        rw [h1, hr.adj L _ le_rfl (by omega)]
        constructor
        · intro hh; left; exact ⟨rfl, by omega⟩
        · rintro (⟨-, hh⟩ | ⟨hh, -⟩)
          · right; omega
          · omega
      · constructor
        · intro hh
          exfalso
          rw [SimpleGraph.compl_adj] at hh
          exact hh.2 (hcomp i (by omega) (by omega) _ (hRY j hj))
        · rintro (⟨hh, -⟩ | ⟨hh, -⟩) <;> omega)
    (by omega)
  have := hole.even hB
  rwa [show La + (L - 2) + 2 = La + L by omega] at this
structure Setup (G : SimpleGraph V) (X Y : Finset V) (p : ℕ → V) (k : ℕ) : Prop where
  berge : IsBerge G
  acX : AC G X
  acY : AC G Y
  disj : ∀ v, v ∈ X → v ∉ Y
  comp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y
  ip : IP G p k
  k4 : 4 ≤ k
  ev : Even k
  pX : ∀ t, t ≤ k → p t ∉ X
  pY : ∀ t, t ≤ k → p t ∉ Y
  x0 : XC G X (p 0)
  xn : ∀ t, 0 < t → t ≤ k → ¬ XC G X (p t)
  yk : XC G Y (p k)
  yn : ∀ t, t < k → ¬ XC G Y (p t)
def SS (X : Finset V) (p : ℕ → V) (k : ℕ) : Set V := {v | v ∈ X ∨ ∃ t, t ≤ k ∧ p t = v}
def NN (X : Finset V) (p : ℕ → V) (k : ℕ) : Set V := {v | v ∈ X ∨ v = p k}
theorem NN_sub {X : Finset V} {p : ℕ → V} {k : ℕ} : NN X p k ⊆ SS X p k := by
  rintro v (h | h)
  · exact Or.inl h
  · exact Or.inr ⟨k, le_rfl, h.symm⟩
namespace Setup
variable {G : SimpleGraph V} {X Y : Finset V} {p : ℕ → V} {k : ℕ}
theorem SS_notY (h : Setup G X Y p k) {v : V} (hv : v ∈ SS X p k) : v ∉ Y := by
  rcases hv with hv | ⟨t, ht, rfl⟩
  · exact h.disj v hv
  · exact h.pY t ht
theorem NN_comp (h : Setup G X Y p k) {v : V} (hv : v ∈ NN X p k) : ∀ y ∈ Y, G.Adj v y := by
  rcases hv with hv | rfl
  · exact h.comp v hv
  · exact h.yk.2
theorem y0_SS (h : Setup G X Y p k) {y0 : V} (hy0 : y0 ∈ Y) : y0 ∉ SS X p k :=
  fun hh => h.SS_notY hh hy0
theorem SS_not_NN (h : Setup G X Y p k) {v : V} (hS : v ∈ SS X p k) (hN : v ∉ NN X p k) :
    ∃ t, t < k ∧ p t = v := by
  rcases hS with hv | ⟨t, ht, rfl⟩
  · exact absurd (Or.inl hv) hN
  · refine ⟨t, ?_, rfl⟩
    rcases Nat.lt_or_ge t k with h1 | h1
    · exact h1
    · exact absurd (Or.inr (by rw [show t = k by omega])) hN
theorem notXC_ex {Z : Finset V} {v : V} (hv : v ∉ Z) (h : ¬ XC G Z v) : ∃ z ∈ Z, ¬ G.Adj v z := by
  by_contra hc
  push Not at hc
  exact h ⟨hv, hc⟩
theorem p_adj (h : Setup G X Y p k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G.Adj (p i) (p j) ↔ (i + 1 = j ∨ j + 1 = i) := h.ip.adj i j hi hj
theorem p_inj (h : Setup G X Y p k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (he : p i = p j) :
    i = j := h.ip.inj i j hi hj he
theorem anti_mem (h : Setup G X Y p k) {y0 : V} {c : ℕ → V} {m : ℕ}
    (hc : RimHole (GP G (SS X p k) (NN X p k) y0)ᶜ c m) (hm5 : 5 ≤ m) (t : ℕ)
    (ht : c t ≠ y0) : c t ∈ SS X p k := by
  by_contra hS
  have hiso := GP_iso (G := G) ht hS (fun hh => hS (NN_sub hh))
  have hne : c t ≠ c (t + 2) := by
    intro he
    exact mod_ne (t := t) (d := 2) (by omega) (by omega) (hc.inj _ _ he).symm
  have hadj : (GP G (SS X p k) (NN X p k) y0)ᶜ.Adj (c t) (c (t + 2)) :=
    (SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hiso _⟩
  rw [hc.adj] at hadj
  rcases hadj with hh | hh
  · exact mod_ne (t := t + 1) (d := 1) (by omega) (by omega) hh.symm
  · exact mod_ne (t := t) (d := 3) (by omega) (by omega) hh
theorem anti_case (h : Setup G X Y p k) {y0 : V} (hy0 : y0 ∈ Y) {c : ℕ → V} {m : ℕ}
    (hc : RimHole (GP G (SS X p k) (NN X p k) y0)ᶜ c m) (hm : Odd m) : False := by
  set H := GP G (SS X p k) (NN X p k) y0 with hHdef
  have hm5 : 5 ≤ m := by have := hc.four; obtain ⟨r, hr⟩ := hm; omega
  have hy0S := h.y0_SS hy0
  have hex : ∃ s, c s = y0 := by
    by_contra hno
    push Not at hno
    have hG : RimHole Gᶜ c m := rim_transfer hc (fun a b => by
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj,
        GP_off (hno a) (hno b) (h.anti_mem hc hm5 a (hno a)) (h.anti_mem hc hm5 b (hno b))])
    exact rim_odd_false h.berge.2 hG hm
  obtain ⟨s, hs⟩ := hex
  have hd := hc.shift s
  set d : ℕ → V := fun t => c (s + t) with hddef
  have hd0 : d 0 = y0 := by simp [hddef, hs]
  have hdne : ∀ t, 0 < t → t < m → d t ≠ y0 := by
    intro t ht0 htm he
    have := hd.inj_lt htm (by omega : 0 < m) (he.trans hd0.symm)
    omega
  have hdS : ∀ t, 0 < t → t < m → d t ∈ SS X p k := fun t ht0 htm =>
    h.anti_mem hc hm5 (s + t) (hdne t ht0 htm)
  have hdY : ∀ t, 0 < t → t < m → d t ∉ Y := fun t ht0 htm => h.SS_notY (hdS t ht0 htm)
  have hnotN : ∀ t, 0 < t → t < m → (t = 1 ∨ t = m - 1) → d t ∉ NN X p k := by
    intro t ht0 htm ht hN
    have hadj : Hᶜ.Adj (d 0) (d t) := by
      rw [hd.adj_lt (by omega) htm]; omega
    rw [SimpleGraph.compl_adj, hd0] at hadj
    exact hadj.2 ((GP_y0 (hdne t ht0 htm)).mpr hN)
  have hNint : ∀ t, 1 < t → t < m - 1 → d t ∈ NN X p k := by
    intro t ht1 htm
    have hnadj : ¬ Hᶜ.Adj (d 0) (d t) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [SimpleGraph.compl_adj, hd0] at hnadj
    push Not at hnadj
    exact (GP_y0 (hdne t (by omega) (by omega))).mp (hnadj (fun e => hdne t (by omega) (by omega) e.symm))
  obtain ⟨iu, hiu, hu⟩ := h.SS_not_NN (hdS 1 (by omega) (by omega)) (hnotN 1 (by omega) (by omega) (Or.inl rfl))
  obtain ⟨iv, hiv, hv⟩ := h.SS_not_NN (hdS (m - 1) (by omega) (by omega))
    (hnotN (m - 1) (by omega) (by omega) (Or.inr rfl))
  have huv : G.Adj (d 1) (d (m - 1)) := by
    have hnc : ¬ Hᶜ.Adj (d 1) (d (m - 1)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    have hne : d 1 ≠ d (m - 1) := fun he => by
      have := hd.inj_lt (by omega) (by omega) he; omega
    rw [SimpleGraph.compl_adj] at hnc
    push Not at hnc
    exact (GP_off (hdne 1 (by omega) (by omega)) (hdne (m - 1) (by omega) (by omega))
      (hdS 1 (by omega) (by omega)) (hdS (m - 1) (by omega) (by omega))).mp (hnc hne)
  have hiuv : iu + 1 = iv ∨ iv + 1 = iu := by
    rw [← hu, ← hv] at huv; exact (h.p_adj hiu.le hiv.le).mp huv
  have hQ : IP Gᶜ (fun t => d (1 + t)) (m - 2) := by
    have := (hd.shift 1).ip (k := m - 2) (by omega)
    refine ip_transfer this (fun i j hi hj => ?_)
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj,
      GP_off (hdne (1 + i) (by omega) (by omega)) (hdne (1 + j) (by omega) (by omega))
        (hdS _ (by omega) (by omega)) (hdS _ (by omega) (by omega))]
  obtain ⟨L, r, hr, hL2, hr0, hrL, hrY⟩ := antipath_via h.acY
    (hdY 1 (by omega) (by omega)) (hdY (m - 1) (by omega) (by omega)) huv
    (notXC_ex (hdY 1 (by omega) (by omega)) (by rw [← hu]; exact h.yn iu hiu))
    (notXC_ex (hdY (m - 1) (by omega) (by omega)) (by rw [← hv]; exact h.yn iv hiv))
  have hevQ : Even (m - 2 + L) := hole_parity h.berge.2 hQ hr (by omega) hL2
    (by simp [hr0]) (by rw [hrL, show 1 + (m - 2) = m - 1 by omega])
    (fun t ht => hdY _ (by omega) (by omega)) hrY
    (fun t ht0 htm => h.NN_comp (hNint _ (by omega) (by omega)))
  have hLodd : Odd L := by
    obtain ⟨a, ha⟩ := hm; obtain ⟨b, hb⟩ := hevQ
    rw [Nat.odd_iff]; omega
  have hpk : G.Adj (p k) (d 1) ∨ G.Adj (p k) (d (m - 1)) := by
    by_contra hno
    push Not at hno
    have hz : ∀ t, t ≤ L → p k ≠ r t := by
      intro t ht he
      by_cases ht0 : t = 0
      · subst ht0; rw [hr0, ← hu] at he; have := h.p_inj le_rfl hiu.le he; omega
      by_cases htL : t = L
      · subst htL; rw [hrL, ← hv] at he; have := h.p_inj le_rfl hiv.le he; omega
      exact h.pY k le_rfl (he ▸ hrY t (by omega) (by omega))
    have hev := apex_even h.berge.2 hr hL2 (p k) hz
      (by rw [hr0, SimpleGraph.compl_adj]
          exact ⟨fun he => hz 0 (by omega) (he.trans hr0.symm), hno.1⟩)
      (by rw [hrL, SimpleGraph.compl_adj]
          exact ⟨fun he => hz L le_rfl (he.trans hrL.symm), hno.2⟩)
      (fun t ht0 htL hh => by
        rw [SimpleGraph.compl_adj] at hh
        exact hh.2 (h.yk.2 _ (hrY t ht0 htL)))
    exact (Nat.not_even_iff_odd.mpr hLodd) hev
  have hidx : 2 ≤ iu ∧ 2 ≤ iv := by
    have hk4 := h.k4
    rcases hpk with hh | hh
    · rw [← hu] at hh; have := (h.p_adj le_rfl hiu.le).mp hh; omega
    · rw [← hv] at hh; have := (h.p_adj le_rfl hiv.le).mp hh; omega
  have huX : d 1 ∉ X := by rw [← hu]; exact h.pX iu hiu.le
  have hvX : d (m - 1) ∉ X := by rw [← hv]; exact h.pX iv hiv.le
  obtain ⟨Ls, sp, hs, hLs2, hs0, hsL, hsX⟩ := antipath_via h.acX huX hvX huv
    (notXC_ex huX (by rw [← hu]; exact h.xn iu (by omega) hiu.le))
    (notXC_ex hvX (by rw [← hv]; exact h.xn iv (by omega) hiv.le))
  have hevS : Even (Ls + L) := hole_parity h.berge.2 hs hr hLs2 hL2 (hs0.trans hr0.symm)
    (hsL.trans hrL.symm)
    (fun t ht => by
      by_cases ht0 : t = 0
      · rw [ht0, hs0]; exact hdY 1 (by omega) (by omega)
      by_cases htL : t = Ls
      · rw [htL, hsL]; exact hdY (m - 1) (by omega) (by omega)
      exact h.disj _ (hsX t (by omega) (by omega)))
    hrY (fun t ht0 htL => h.comp _ (hsX t ht0 htL))
  have hLsodd : Odd Ls := by
    obtain ⟨b, hb⟩ := hevS; obtain ⟨a, ha⟩ := hLodd
    rw [Nat.odd_iff]; omega
  have hz : ∀ t, t ≤ Ls → p 0 ≠ sp t := by
    intro t ht he
    by_cases ht0 : t = 0
    · subst ht0; rw [hs0, ← hu] at he; have := h.p_inj (by omega) hiu.le he; omega
    by_cases htL : t = Ls
    · subst htL; rw [hsL, ← hv] at he; have := h.p_inj (by omega) hiv.le he; omega
    exact h.pX 0 (by omega) (he ▸ hsX t (by omega) (by omega))
  have hev := apex_even h.berge.2 hs hLs2 (p 0) hz
    (by rw [hs0, SimpleGraph.compl_adj, ← hu]
        refine ⟨fun he => ?_, fun hh => ?_⟩
        · have := h.p_inj (by omega) hiu.le he; omega
        · have := (h.p_adj (by omega) hiu.le).mp hh; omega)
    (by rw [hsL, SimpleGraph.compl_adj, ← hv]
        refine ⟨fun he => ?_, fun hh => ?_⟩
        · have := h.p_inj (by omega) hiv.le he; omega
        · have := (h.p_adj (by omega) hiv.le).mp hh; omega)
    (fun t ht0 htL hh => by
      rw [SimpleGraph.compl_adj] at hh
      exact hh.2 (h.x0.2 _ (hsX t ht0 htL)))
  exact (Nat.not_even_iff_odd.mpr hLsodd) hev
end Setup
end Core
theorem mono_of_steps (f : ℕ → ℕ) (L : ℕ) (hL : 2 ≤ L)
    (hstep : ∀ t, 1 ≤ t → t + 1 ≤ L → (f t + 1 = f (t + 1) ∨ f (t + 1) + 1 = f t))
    (hinj : ∀ t t', 1 ≤ t → t ≤ L → 1 ≤ t' → t' ≤ L → f t = f t' → t = t') :
    (∀ t, 1 ≤ t → t ≤ L → f t = f 1 + (t - 1)) ∨ (∀ t, 1 ≤ t → t ≤ L → f t + (t - 1) = f 1) := by
  have h2e : f (1 + 1) = f 2 := rfl
  rcases hstep 1 le_rfl hL with h1 | h1
  · left
    intro t
    induction t using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 hnL
      by_cases hn : n ≤ 2
      · interval_cases n
        · simp
        · omega
      · have e1 := ih (n - 1) (by omega) (by omega) (by omega)
        have e2 := ih (n - 2) (by omega) (by omega) (by omega)
        rcases hstep (n - 1) (by omega) (by omega) with hh | hh
        · rw [show n - 1 + 1 = n by omega] at hh; omega
        · rw [show n - 1 + 1 = n by omega] at hh
          have := hinj n (n - 2) (by omega) hnL (by omega) (by omega) (by omega)
          omega
  · right
    intro t
    induction t using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 hnL
      by_cases hn : n ≤ 2
      · interval_cases n
        · simp
        · omega
      · have e1 := ih (n - 1) (by omega) (by omega) (by omega)
        have e2 := ih (n - 2) (by omega) (by omega) (by omega)
        rcases hstep (n - 1) (by omega) (by omega) with hh | hh
        · rw [show n - 1 + 1 = n by omega] at hh
          have := hinj n (n - 2) (by omega) hnL (by omega) (by omega) (by omega)
          omega
        · rw [show n - 1 + 1 = n by omega] at hh; omega
section Core2
variable {V : Type*} [Fintype V] [DecidableEq V]
def Out1 (G : SimpleGraph V) (X : Finset V) (p : ℕ → V) (k : ℕ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ¬ G.Adj a b ∧ (∀ t, 0 < t → t ≤ k → (G.Adj a (p t) ↔ t = 1)) ∧
    (∀ t, 0 < t → t ≤ k → (G.Adj b (p t) ↔ t = k))
def Out2 (G : SimpleGraph V) (Y : Finset V) (p : ℕ → V) (k : ℕ) : Prop :=
  ∃ a ∈ Y, ∃ b ∈ Y, ¬ G.Adj a b ∧ (∀ t, t < k → (G.Adj a (p t) ↔ t = 0)) ∧
    (∀ t, t < k → (G.Adj b (p t) ↔ t + 1 = k))
namespace Setup
variable {G : SimpleGraph V} {X Y : Finset V} {p : ℕ → V} {k : ℕ}
theorem hole_case (h : Setup G X Y p k) {y0 : V} (hy0 : y0 ∈ Y) {c : ℕ → V} {m : ℕ}
    (hc : RimHole (GP G (SS X p k) (NN X p k) y0) c m) (hm : Odd m) (hm7 : 7 ≤ m) :
    Out2 G Y p k := by
  set H := GP G (SS X p k) (NN X p k) y0 with hHdef
  have hmem : ∀ t, c t ≠ y0 → c t ∈ SS X p k := fun t ht =>
    GP_mem NN_sub ((hc.adj t (t + 1)).mpr (Or.inl rfl)) ht
  have hex : ∃ s, c s = y0 := by
    by_contra hno
    push Not at hno
    have hG : RimHole G c m := rim_transfer hc (fun a b =>
      GP_off (hno a) (hno b) (hmem a (hno a)) (hmem b (hno b)))
    exact rim_odd_false h.berge.1 hG hm
  obtain ⟨s, hs⟩ := hex
  have hd := hc.shift s
  set d : ℕ → V := fun t => c (s + t) with hddef
  have hd0 : d 0 = y0 := by simp [hddef, hs]
  have hdne : ∀ t, 0 < t → t < m → d t ≠ y0 := by
    intro t ht0 htm he
    have := hd.inj_lt htm (by omega : 0 < m) (he.trans hd0.symm)
    omega
  have hdS : ∀ t, 0 < t → t < m → d t ∈ SS X p k := fun t ht0 htm =>
    hmem (s + t) (hdne t ht0 htm)
  have hdY : ∀ t, 0 < t → t < m → d t ∉ Y := fun t ht0 htm => h.SS_notY (hdS t ht0 htm)
  set ℓ := m - 2 with hℓ
  set q : ℕ → V := fun t => d (1 + t) with hqdef
  have hq : IP G q ℓ := by
    have := (hd.shift 1).ip (k := m - 2) (by omega)
    refine ip_transfer this (fun i j hi hj => ?_)
    exact GP_off (hdne (1 + i) (by omega) (by omega)) (hdne (1 + j) (by omega) (by omega))
        (hdS _ (by omega) (by omega)) (hdS _ (by omega) (by omega))
  have hqS : ∀ t, t ≤ ℓ → q t ∈ SS X p k := fun t ht => hdS (1 + t) (by omega) (by omega)
  have hqY : ∀ t, t ≤ ℓ → q t ∉ Y := fun t ht => h.SS_notY (hqS t ht)
  have hendN : ∀ t, (t = 0 ∨ t = ℓ) → q t ∈ NN X p k := by
    intro t ht
    have hadj : H.Adj (d 0) (d (1 + t)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [hd0] at hadj
    exact (GP_y0 (hdne (1 + t) (by omega) (by omega))).mp hadj
  have hintN : ∀ t, 0 < t → t < ℓ → q t ∉ NN X p k := by
    intro t ht0 htl hN
    have hnadj : ¬ H.Adj (d 0) (d (1 + t)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [hd0] at hnadj
    exact hnadj ((GP_y0 (hdne (1 + t) (by omega) (by omega))).mpr hN)
  have hint : ∀ t, 0 < t → t < ℓ → ∃ j, j < k ∧ p j = q t := fun t ht0 htl =>
    h.SS_not_NN (hqS t htl.le) (hintN t ht0 htl)
  have hXC : ∀ t, (t = 0 ∨ t = ℓ) → XC G Y (q t) := fun t ht =>
    ⟨hqY t (by omega), h.NN_comp (hendN t ht)⟩
  have hnXC : ∀ t, 0 < t → t < ℓ → ¬ XC G Y (q t) := by
    intro t ht0 htl
    obtain ⟨j, hj, hjq⟩ := hint t ht0 htl
    rw [← hjq]; exact h.yn j hj
  have hℓodd : Odd ℓ := by obtain ⟨r, hr⟩ := hm; exact ⟨r - 1, by omega⟩
  rcases wonderful h.berge h.acY ℓ q hq hℓodd hqY (hXC 0 (Or.inl rfl)) (hXC ℓ (Or.inr rfl)) with
    ⟨i, hi, h1, h2⟩ | ⟨h5, a, b, hl⟩ | ⟨h3, -⟩
  · exfalso
    by_cases hi0 : i = 0
    · subst hi0; exact hnXC 1 (by omega) (by omega) h2
    · exact hnXC i (by omega) hi h1
  rotate_left
  · omega
  have hR := leapPath_IP hq h5 hqY hl
  obtain ⟨haY, hbY, hab, hnab, hA, hB⟩ := hl
  set R := leapPath q ℓ a b with hRdef
  have hR0 : R 0 = a := leapPath_zero q ℓ a b
  have hRl : R ℓ = b := leapPath_last q (by omega) a b
  have hRm : ∀ t, 0 < t → t < ℓ → R t = q t := fun t h0 h1 => leapPath_mid q h0 h1 a b
  have hpk : ∃ t0, 0 < t0 ∧ t0 < ℓ ∧ G.Adj (p k) (q t0) := by
    by_contra hno
    push Not at hno
    have hz : ∀ t, t ≤ ℓ → p k ≠ R t := by
      intro t ht he
      by_cases ht0 : t = 0
      · subst ht0; rw [hR0] at he; exact h.pY k le_rfl (he ▸ haY)
      by_cases htl : t = ℓ
      · subst htl; rw [hRl] at he; exact h.pY k le_rfl (he ▸ hbY)
      rw [hRm t (by omega) (by omega)] at he
      exact hintN t (by omega) (by omega) (Or.inr he.symm)
    have hev := apex_even h.berge.1 hR (by omega) (p k) hz
      (by rw [hR0]; exact h.yk.2 a haY) (by rw [hRl]; exact h.yk.2 b hbY)
      (fun t ht0 htl hh => by rw [hRm t ht0 htl] at hh; exact hno t ht0 htl hh)
    exact (Nat.not_even_iff_odd.mpr hℓodd) hev
  obtain ⟨t0, ht00, ht0l, hadj0⟩ := hpk
  choose σ hσ using fun t => (show ∃ j, (0 < t ∧ t < ℓ) → j < k ∧ p j = q t from by
    by_cases ht : 0 < t ∧ t < ℓ
    · obtain ⟨j, hj⟩ := hint t ht.1 ht.2; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun hh => absurd hh ht⟩)
  have hσk : ∀ t, 0 < t → t < ℓ → σ t < k := fun t a b => (hσ t ⟨a, b⟩).1
  have hσq : ∀ t, 0 < t → t < ℓ → p (σ t) = q t := fun t a b => (hσ t ⟨a, b⟩).2
  have hσt0 : σ t0 + 1 = k := by
    rw [← hσq t0 ht00 ht0l] at hadj0
    have := (h.p_adj le_rfl (hσk t0 ht00 ht0l).le).mp hadj0
    have := hσk t0 ht00 ht0l; omega
  have hmono := mono_of_steps σ (ℓ - 1) (by omega)
    (fun t ht1 htL => by
      have hh := (hq.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl)
      rw [← hσq t (by omega) (by omega), ← hσq (t + 1) (by omega) (by omega)] at hh
      have := (h.p_adj (hσk t (by omega) (by omega)).le (hσk (t + 1) (by omega) (by omega)).le).mp hh
      omega)
    (fun t t' ht1 htL ht1' htL' he => by
      have hh : q t = q t' := by
        rw [← hσq t (by omega) (by omega), ← hσq t' (by omega) (by omega), he]
      exact hq.inj t t' (by omega) (by omega) hh)
  have hkev := h.ev
  have hlo : ℓ ≤ k + 1 ∧ ∀ t, 0 < t → t < ℓ → k + 1 - ℓ ≤ σ t := by
    rcases hmono with hinc | hdec
    · have e1 := hinc t0 (by omega) (by omega)
      have e2 := hinc (ℓ - 1) (by omega) le_rfl
      have e3 := hσk (ℓ - 1) (by omega) (by omega)
      refine ⟨by omega, fun t ht0 htl => ?_⟩
      have := hinc t (by omega) (by omega); omega
    · have e1 := hdec t0 (by omega) (by omega)
      have e2 := hdec (ℓ - 1) (by omega) le_rfl
      have e3 := hσk 1 (by omega) (by omega)
      refine ⟨by omega, fun t ht0 htl => ?_⟩
      have := hdec t (by omega) (by omega)
      have e4 := hσk t ht0 htl; omega
  by_cases hlo0 : ℓ = k + 1
  · 
    rcases hmono with hinc | hdec
    · have hσ1 : σ 1 = 0 := by
        have e1 := hinc t0 (by omega) (by omega)
        have e2 := hinc (ℓ - 1) (by omega) le_rfl
        have e3 := hσk (ℓ - 1) (by omega) (by omega); omega
      have hpq : ∀ t, t < k → p t = q (t + 1) := by
        intro t ht
        have := hinc (t + 1) (by omega) (by omega)
        rw [← hσq (t + 1) (by omega) (by omega), this, hσ1]; congr 1; omega
      refine ⟨a, haY, b, hbY, hnab, fun t ht => ?_, fun t ht => ?_⟩
      · rw [hpq t ht, hA (t + 1) (by omega)]; omega
      · rw [hpq t ht, hB (t + 1) (by omega)]; omega
    · have hσ1 : σ 1 + 1 = k := by
        have e1 := hdec t0 (by omega) (by omega)
        have e3 := hσk 1 (by omega) (by omega); omega
      have hpq : ∀ t, t < k → p t = q (k - t) := by
        intro t ht
        have := hdec (k - t) (by omega) (by omega)
        rw [← hσq (k - t) (by omega) (by omega)]; congr 1; omega
      refine ⟨b, hbY, a, haY, fun hh => hnab hh.symm, fun t ht => ?_, fun t ht => ?_⟩
      · rw [hpq t ht, hB (k - t) (by omega)]; omega
      · rw [hpq t ht, hA (k - t) (by omega)]; omega
  · 
    exfalso
    obtain ⟨hlek, hge⟩ := hlo
    have hlo2 : 2 ≤ k + 1 - ℓ := by
      obtain ⟨r1, hr1⟩ := hkev; obtain ⟨r2, hr2⟩ := hℓodd; omega
    have hRX : ∀ i, i ≤ ℓ → R i ∉ X := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [hR0]; exact fun hh => h.disj a hh haY
      by_cases hil : i = ℓ
      · subst hil; rw [hRl]; exact fun hh => h.disj b hh hbY
      rw [hRm i (by omega) (by omega)]
      exact fun hh => hintN i (by omega) (by omega) (Or.inl hh)
    have hRint : ∀ t, 0 < t → t < ℓ → ¬ XC G X (R t) := by
      intro t ht0 htl
      rw [hRm t ht0 htl, ← hσq t ht0 htl]
      exact h.xn _ (by have := hge t ht0 htl; omega) (hσk t ht0 htl).le
    obtain ⟨t, ht0, htl, hadj⟩ := corollary_2_1 h.berge h.acX hR hℓodd hRX
      (by rw [hR0]; exact ⟨fun hh => h.disj a hh haY, fun x hx => (h.comp x hx a haY).symm⟩)
      (by rw [hRl]; exact ⟨fun hh => h.disj b hh hbY, fun x hx => (h.comp x hx b hbY).symm⟩)
      (by
        rintro ⟨i, hi, h1, h2⟩
        by_cases hi0 : i = 0
        · subst hi0; exact hRint 1 (by omega) (by omega) h2
        · exact hRint i (by omega) hi h1)
      h.x0
    rw [hRm t ht0 htl, ← hσq t ht0 htl] at hadj
    have := (h.p_adj (by omega) (hσk t ht0 htl).le).mp hadj
    have := hge t ht0 htl
    omega
end Setup
end Core2
section Core3
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem rim_five {H : SimpleGraph V} {c : ℕ → V} (h : RimHole H c 5) :
    RimHole Hᶜ (fun t => c (2 * t)) 5 := by
  refine ⟨by norm_num, fun t => ?_, fun a b hab => ?_, fun a b => ?_⟩
  · show c (2 * (t + 5)) = c (2 * t)
    rw [show 2 * (t + 5) = 2 * t + 5 + 5 by ring, h.per, h.per]
  · have := h.inj _ _ hab; omega
  · show Hᶜ.Adj (c (2 * a)) (c (2 * b)) ↔ _
    rw [SimpleGraph.compl_adj, h.adj]
    have hne : c (2 * a) ≠ c (2 * b) ↔ (2 * a) % 5 ≠ (2 * b) % 5 := by
      constructor
      · intro hh he; apply hh; rw [← h.mod (2 * a), ← h.mod (2 * b), he]
      · intro hh he; exact hh (h.inj _ _ he)
    rw [hne]
    have key : ∀ x, x < 5 → ∀ y, y < 5 → (((2 * x) % 5 ≠ (2 * y) % 5 ∧
        ¬((2 * x + 1) % 5 = (2 * y) % 5 ∨ (2 * y + 1) % 5 = (2 * x) % 5)) ↔
        ((x + 1) % 5 = y ∨ (y + 1) % 5 = x)) := by decide
    have e1 : (2 * a) % 5 = (2 * (a % 5)) % 5 := by omega
    have e2 : (2 * b) % 5 = (2 * (b % 5)) % 5 := by omega
    have e3 : (2 * a + 1) % 5 = (2 * (a % 5) + 1) % 5 := by omega
    have e4 : (2 * b + 1) % 5 = (2 * (b % 5) + 1) % 5 := by omega
    have e5 : (a + 1) % 5 = (a % 5 + 1) % 5 := by omega
    have e6 : (b + 1) % 5 = (b % 5 + 1) % 5 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
namespace Setup
variable {G : SimpleGraph V} {X Y : Finset V} {p : ℕ → V} {k : ℕ}
theorem berge_case (h : Setup G X Y p k) {y0 : V} (hy0 : y0 ∈ Y)
    (hB : IsBerge (GP G (SS X p k) (NN X p k) y0)) : Out1 G X p k := by
  set H := GP G (SS X p k) (NN X p k) y0 with hHdef
  have hpne : ∀ t, t ≤ k → p t ≠ y0 := fun t ht he => h.pY t ht (he ▸ hy0)
  have hpS : ∀ t, t ≤ k → p t ∈ SS X p k := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hxne : ∀ x ∈ X, x ≠ y0 := fun x hx he => h.disj x hx (he ▸ hy0)
  have hxS : ∀ x ∈ X, x ∈ SS X p k := fun x hx => Or.inl hx
  set P' : ℕ → V := fun t => if t ≤ k then p t else y0 with hP'
  have hPl : ∀ t, t ≤ k → P' t = p t := fun t ht => by simp [hP', ht]
  have hPk : P' (k + 1) = y0 := by simp [hP']
  have hy0N : ∀ t, t ≤ k → (H.Adj (p t) y0 ↔ t = k) := by
    intro t ht
    rw [H.adj_comm, GP_y0 (hpne t ht)]
    constructor
    · rintro (hh | hh)
      · exact absurd hh (h.pX t ht)
      · exact h.p_inj ht le_rfl hh
    · intro hh; right; rw [hh]
  have hIP : IP H P' (k + 1) := by
    refine ⟨fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
    · by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
      · rw [hPl i hik, hPl j hjk] at he; exact h.p_inj hik hjk he
      · rw [hPl i hik, show j = k + 1 by omega, hPk] at he; exact absurd he (hpne i hik)
      · rw [hPl j hjk, show i = k + 1 by omega, hPk] at he; exact absurd he.symm (hpne j hjk)
      · omega
    · by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
      · rw [hPl i hik, hPl j hjk, GP_off (hpne i hik) (hpne j hjk) (hpS i hik) (hpS j hjk)]
        exact h.p_adj hik hjk
      · rw [hPl i hik, show j = k + 1 by omega, hPk, hy0N i hik]; omega
      · rw [hPl j hjk, show i = k + 1 by omega, hPk, H.adj_comm, hy0N j hjk]; omega
      · rw [show i = k + 1 by omega, show j = k + 1 by omega, hPk]
        simp only [SimpleGraph.irrefl, false_iff]; omega
  have hAC : AC H X := ⟨h.acX.1, fun a ha b hb => (h.acX.2 a ha b hb).mono (fun u v huv => by
    obtain ⟨hc, hu, hv⟩ := huv
    refine ⟨?_, hu, hv⟩
    rw [SimpleGraph.compl_adj] at hc ⊢
    rw [GP_off (hxne u hu) (hxne v hv) (hxS u hu) (hxS v hv)]
    exact hc)⟩
  have hodd : Odd (k + 1) := by obtain ⟨r, hr⟩ := h.ev; exact ⟨r, by omega⟩
  have hPX : ∀ i, i ≤ k + 1 → P' i ∉ X := by
    intro i hi
    by_cases hik : i ≤ k
    · rw [hPl i hik]; exact h.pX i hik
    · rw [show i = k + 1 by omega, hPk]; exact fun hh => h.disj y0 hh hy0
  have hxcT : ∀ t, t ≤ k → XC H X (p t) → XC G X (p t) := fun t ht hh =>
    ⟨hh.1, fun x hx => (GP_off (hpne t ht) (hxne x hx) (hpS t ht) (hxS x hx)).mp (hh.2 x hx)⟩
  have h0 : XC H X (P' 0) := by
    rw [hPl 0 (by omega)]
    exact ⟨h.x0.1, fun x hx =>
      (GP_off (hpne 0 (by omega)) (hxne x hx) (hpS 0 (by omega)) (hxS x hx)).mpr (h.x0.2 x hx)⟩
  have hk1 : XC H X (P' (k + 1)) := by
    rw [hPk]
    exact ⟨fun hh => h.disj y0 hh hy0, fun x hx => (GP_y0 (hxne x hx)).mpr (Or.inl hx)⟩
  have hk4 := h.k4
  rcases wonderful hB hAC (k + 1) P' hIP hodd hPX h0 hk1 with
    ⟨i, hi, h1, h2⟩ | ⟨h5, a, b, haX, hbX, hab, hnab, hA, hB'⟩ | ⟨h3, -⟩
  · exfalso
    rw [hPl i (by omega)] at h1
    have hi0 : i = 0 := by
      by_contra hne
      exact h.xn i (by omega) (by omega) (hxcT i (by omega) h1)
    subst hi0
    rw [hPl 1 (by omega)] at h2
    exact h.xn 1 (by omega) (by omega) (hxcT 1 (by omega) h2)
  · refine ⟨a, haX, b, hbX, fun hh => hnab ((GP_off (hxne a haX) (hxne b hbX) (hxS a haX)
      (hxS b hbX)).mpr hh), fun t ht0 htk => ?_, fun t ht0 htk => ?_⟩
    · rw [← GP_off (hxne a haX) (hpne t htk) (hxS a haX) (hpS t htk) (N := NN X p k),
        ← hPl t htk, hA t (by omega)]
      omega
    · rw [← GP_off (hxne b hbX) (hpne t htk) (hxS b hbX) (hpS t htk) (N := NN X p k),
        ← hPl t htk, hB' t (by omega)]
      omega
  · omega
theorem core (h : Setup G X Y p k) : Out1 G X p k ∨ Out2 G Y p k := by
  obtain ⟨y0, hy0⟩ := h.acY.1
  by_cases hB : IsBerge (GP G (SS X p k) (NN X p k) y0)
  · exact Or.inl (h.berge_case hy0 hB)
  · right
    unfold IsBerge at hB
    rw [not_and_or] at hB
    push Not at hB
    rcases hB with ⟨L, hL, hodd⟩ | ⟨L, hL, hodd⟩
    · have hc := rimHole_of_isHole hL y0
      rw [Nat.not_even_iff_odd] at hodd
      have h4 := hL.1
      by_cases h7 : 7 ≤ L.length
      · exact h.hole_case hy0 hc hodd h7
      · exfalso
        have h5 : L.length = 5 := by obtain ⟨r, hr⟩ := hodd; omega
        rw [h5] at hc
        exact h.anti_case hy0 (rim_five hc) ⟨2, rfl⟩
    · exfalso
      rw [Nat.not_even_iff_odd] at hodd
      exact h.anti_case hy0 (rimHole_of_isHole hL y0) hodd
end Setup
end Core3
section Wrap
variable {V : Type*}
theorem wrap_get (a b : V) (M : List V) (i : ℕ) (hi : i < (a :: (M ++ [b])).length) :
    (a :: (M ++ [b]))[i] = if i = 0 then a else if h : i - 1 < M.length then M[i - 1] else b := by
  rcases i with _ | i
  · simp
  · simp only [List.getElem_cons_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    rw [List.getElem_append]
    split_ifs with h1
    · rfl
    · simp only [List.length_cons, List.length_append, List.length_nil] at hi
      simp [show i = M.length by omega]
theorem ip_wrap {G : SimpleGraph V} {M : List V} (hM : IsInducedPath G M) {a b : V}
    (haM : a ∉ M) (hbM : b ∉ M) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (ha : ∀ i (h : i < M.length), G.Adj a M[i] ↔ i = 0)
    (hb : ∀ i (h : i < M.length), G.Adj b M[i] ↔ i + 1 = M.length) :
    IsInducedPath G (a :: (M ++ [b])) := by
  obtain ⟨hne, hnd, hadj⟩ := hM
  have hpos : 0 < M.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hnd, List.nodup_singleton b, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨haM, hab⟩
    · intro x hx y hy; rw [List.mem_singleton] at hy; subst hy; exact fun h => hbM (h ▸ hx)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.get_eq_getElem]
    rw [wrap_get, wrap_get]
    simp only [List.length_cons, List.length_append, List.length_nil] at hi hj
    have hM' : ∀ (x y : ℕ) (hx : x < M.length) (hy : y < M.length),
        G.Adj M[x] M[y] ↔ (x + 1 = y ∨ y + 1 = x) := fun x y hx hy => hadj ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · simp only [hi0, hj0, if_true, SimpleGraph.irrefl, false_iff]; (try simp only [or_false, false_or]); omega
    · simp only [hi0, hj0, if_true, if_false]
      split_ifs with hj1
      · rw [ha _ hj1]; (try simp only [or_false, false_or]); omega
      · simp only [hnab, false_iff]; (try simp only [or_false, false_or]); omega
    · simp only [hi0, hj0, if_true, if_false]
      split_ifs with hi1
      · rw [G.adj_comm, ha _ hi1]; (try simp only [or_false, false_or]); omega
      · simp only [G.adj_comm b a, hnab, false_iff]; (try simp only [or_false, false_or]); omega
    · simp only [hi0, hj0, if_false]
      split_ifs with hi1 hj1 hj1
      · rw [hM' _ _ hi1 hj1]; (try simp only [or_false, false_or]); omega
      · rw [G.adj_comm, hb _ hi1]; (try simp only [or_false, false_or]); omega
      · rw [hb _ hj1]; (try simp only [or_false, false_or]); omega
      · have : i = j := by omega
        simp only [SimpleGraph.irrefl, false_iff]; (try simp only [or_false, false_or]); omega
end Wrap
section Core4
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem core2 {G : SimpleGraph V} (hB : IsBerge G) {X Y : Finset V} (acX : AC G X) (acY : AC G Y)
    (disj : ∀ v, v ∈ X → v ∉ Y) (comp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {p : ℕ → V}
    (hp : IP G p 2) (pX : ∀ t, t ≤ 2 → p t ∉ X) (pY : ∀ t, t ≤ 2 → p t ∉ Y)
    (x0 : XC G X (p 0)) (xn : ∀ t, 0 < t → t ≤ 2 → ¬ XC G X (p t)) (yk : XC G Y (p 2))
    (yn : ∀ t, t < 2 → ¬ XC G Y (p t)) :
    ∃ LQ q LR r, IP Gᶜ q LQ ∧ 2 ≤ LQ ∧ q 0 = p 1 ∧ q LQ = p 2 ∧
      (∀ t, 0 < t → t < LQ → q t ∈ X) ∧ IP Gᶜ r LR ∧ 2 ≤ LR ∧ r 0 = p 0 ∧ r LR = p 1 ∧
      (∀ t, 0 < t → t < LR → r t ∈ Y) ∧ (Odd LQ ↔ ¬ Odd LR) := by
  have hadj : ∀ i j, i ≤ 2 → j ≤ 2 → (G.Adj (p i) (p j) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun i j hi hj => hp.adj i j hi hj
  have hinj : ∀ i j, i ≤ 2 → j ≤ 2 → p i = p j → i = j := fun i j hi hj he => hp.inj i j hi hj he
  obtain ⟨LQ, q, hq, hLQ, hq0, hqL, hqX⟩ := antipath_via acX (pX 1 (by omega)) (pX 2 le_rfl)
    ((hadj 1 2 (by omega) le_rfl).mpr (Or.inl rfl))
    (Setup.notXC_ex (pX 1 (by omega)) (xn 1 (by omega) (by omega)))
    (Setup.notXC_ex (pX 2 le_rfl) (xn 2 (by omega) le_rfl))
  obtain ⟨LR, r, hr, hLR, hr0, hrL, hrY⟩ := antipath_via acY (pY 0 (by omega)) (pY 1 (by omega))
    ((hadj 0 1 (by omega) (by omega)).mpr (Or.inl rfl))
    (Setup.notXC_ex (pY 0 (by omega)) (yn 0 (by omega)))
    (Setup.notXC_ex (pY 1 (by omega)) (yn 1 (by omega)))
  refine ⟨LQ, q, LR, r, hq, hLQ, hq0, hqL, hqX, hr, hLR, hr0, hrL, hrY, ?_⟩
  have hqv : ∀ i, i ≤ LQ → q i = p 1 ∨ q i = p 2 ∨ q i ∈ X := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact Or.inl hq0
    by_cases hiL : i = LQ
    · subst hiL; exact Or.inr (Or.inl hqL)
    · exact Or.inr (Or.inr (hqX i (by omega) (by omega)))
  have hA := hq.append (IP.single Gᶜ (p 0))
    (fun i j hi hj he => by
      rcases hqv i hi with h | h | h
      · rw [h] at he; have := hinj 1 0 (by omega) (by omega) he; omega
      · rw [h] at he; have := hinj 2 0 (by omega) (by omega) he; omega
      · exact pX 0 (by omega) (he ▸ h))
    (fun i j hi hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [and_true]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hq0, SimpleGraph.compl_adj]
        constructor
        · intro hh; exact absurd ((hadj 1 0 (by omega) (by omega)).mpr (Or.inr rfl)) hh.2
        · intro hh; omega
      by_cases hiL : i = LQ
      · subst hiL
        rw [hqL, SimpleGraph.compl_adj]
        refine ⟨fun _ => rfl, fun _ => ⟨fun he => ?_, fun hh => ?_⟩⟩
        · have := hinj 2 0 le_rfl (by omega) he; omega
        · have := (hadj 2 0 le_rfl (by omega)).mp hh; omega
      · rw [SimpleGraph.compl_adj]
        constructor
        · intro hh; exact absurd ((x0.2 _ (hqX i (by omega) (by omega))).symm) hh.2
        · intro hh; omega)
  have hR' := hr.rev
  have hev := hole_parity hB.2 hA hR' (by omega) hLR
    (by rw [app_le (by omega), hq0]; simp [hrL])
    (by rw [app_gt (by omega)]; simp [hr0])
    (fun t ht => by
      by_cases htL : t ≤ LQ
      · rw [app_le htL]
        rcases hqv t htL with h | h | h
        · rw [h]; exact pY 1 (by omega)
        · rw [h]; exact pY 2 le_rfl
        · exact disj _ h
      · rw [app_gt (by omega)]; exact pY 0 (by omega))
    (fun t ht0 htL => hrY _ (by omega) (by omega))
    (fun t ht0 htL y hy => by
      rw [app_le (by omega)]
      by_cases htQ : t = LQ
      · rw [htQ, hqL]; exact yk.2 y hy
      · exact comp _ (hqX t ht0 (by omega)) y hy)
  obtain ⟨c, hc⟩ := hev
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
  · intro hh
    rw [Nat.not_odd_iff_even] at hh
    obtain ⟨b, hb⟩ := hh
    exact ⟨c - b - 1, by omega⟩
end Core4
section Lists
variable {V : Type*}
theorem ip_tail {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) (h2 : 2 ≤ P.length) :
    IsInducedPath G P.tail := by
  obtain ⟨hne, hnd, hadj⟩ := hP
  refine ⟨?_, hnd.sublist (List.tail_sublist P), ?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.length_tail] at hi hj
    have := hadj ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_tail] at this ⊢
    rw [this]; omega
theorem ip_dropLast {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) (h2 : 2 ≤ P.length) :
    IsInducedPath G P.dropLast := by
  obtain ⟨hne, hnd, hadj⟩ := hP
  refine ⟨?_, hnd.sublist (List.dropLast_sublist P), ?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.length_dropLast] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_dropLast] at this ⊢
    exact this
theorem pathVia_of_IP {H : SimpleGraph V} {q : ℕ → V} {L : ℕ} (hq : IP H q L) {u v : V}
    {Z : Set V} (hu : q 0 = u) (hv : q L = v) (hint : ∀ t, 0 < t → t < L → q t ∈ Z) :
    IsPathVia H ((List.range (L + 1)).map q) u v Z := by
  refine ⟨isInducedPath_of_IP hq, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_range]; simp [hu]
  · rw [List.getLast?_eq_getElem?]; simp [hv]
  · rintro w ⟨i, hi0, hiL, hw⟩
    simp only [List.length_map, List.length_range] at hiL
    rw [List.getElem?_map, List.getElem?_range (by omega)] at hw
    simp only [Option.map_some, Option.some.injEq] at hw
    rw [← hw]; exact hint i hi0 (by omega)
theorem mem_interior {L : List V} (hnd : L.Nodup) {u v w : V} (hu : L.head? = some u)
    (hv : L.getLast? = some v) (hw : w ∈ L) (hwu : w ≠ u) (hwv : w ≠ v) : w ∈ Interior L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨i, ?_, ?_, List.getElem?_eq_getElem hi⟩
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hu
      exact absurd (Option.some.inj hu) hwu
    · exact h
  · by_contra hc
    have : i = L.length - 1 := by omega
    subst this
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi] at hv
    exact hwv (Option.some.inj hv)
end Lists
section Final
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem getD_head {P : List V} {u d : V} (h : P.head? = some u) : P.getD 0 d = u := by
  rw [List.head?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_last {P : List V} {w d : V} (h : P.getLast? = some w) :
    P.getD (P.length - 1) d = w := by
  rw [List.getLast?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_mem {P : List V} {s : ℕ} (d : V) (hs : s < P.length) : P.getD s d ∈ P := by
  rw [getD_eq_getElem' d hs]; exact List.getElem_mem hs
theorem l29 (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (hpos : 2 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1) (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = pn) :
    (5 ≤ P.length ∧ ∃ x1 ∈ X, ∃ x2 ∈ X, ¬ G.Adj x1 x2 ∧ IsInducedPath G (x1 :: (P.tail ++ [x2]))) ∨
      (5 ≤ P.length ∧ ∃ y1 ∈ Y, ∃ y2 ∈ Y, ¬ G.Adj y1 y2 ∧
        IsInducedPath G (y1 :: (P.dropLast ++ [y2]))) ∨
      (P.length = 3 ∧ ∃ Q R p2, P[1]? = some p2 ∧ IsPathVia Gᶜ Q p2 pn X ∧ IsPathVia Gᶜ R p1 p2 Y ∧
        (Odd (Q.length - 1) ↔ ¬ Odd (R.length - 1))) := by
  classical
  have acX := ac_of_conn hXn hX
  have acY := ac_of_conn hYn hY
  set k := P.length - 1 with hk
  set p : ℕ → V := fun t => P.getD t p1 with hpdef
  have hp : IP G p k := IP_of_isInducedPath hP p1
  have hp0 : p 0 = p1 := getD_head h1
  have hpk : p k = pn := getD_last hn
  have hpmem : ∀ t, t ≤ k → p t ∈ P := fun t ht => getD_mem p1 (by omega)
  have hpget : ∀ t (h : t < P.length), P[t] = p t := fun t h => (getD_eq_getElem' p1 h).symm
  have disj : ∀ v, v ∈ yf X → v ∉ yf Y := by
    intro v hv hv'; rw [mem_yf] at hv hv'; exact Set.disjoint_left.mp hXY hv hv'
  have comp : ∀ x ∈ yf X, ∀ y ∈ yf Y, G.Adj x y := by
    intro x hx y hy; rw [mem_yf] at hx hy; exact hXYc x hx y hy
  have pX : ∀ t, t ≤ k → p t ∉ yf X := fun t ht => by rw [mem_yf]; exact (hPX _ (hpmem t ht)).1
  have pY : ∀ t, t ≤ k → p t ∉ yf Y := fun t ht => by rw [mem_yf]; exact (hPX _ (hpmem t ht)).2
  have x0 : XC G (yf X) (p 0) := by
    rw [hp0]; exact xc_of (hPX p1 (List.mem_of_mem_head? h1)).1
      ((hXc p1 (List.mem_of_mem_head? h1)).mpr rfl)
  have xn : ∀ t, 0 < t → t ≤ k → ¬ XC G (yf X) (p t) := by
    intro t ht0 htk hh
    have := (hXc _ (hpmem t htk)).mp (xc_iff.mp hh).2
    rw [← hp0] at this
    have := hp.inj t 0 htk (by omega) this; omega
  have yk : XC G (yf Y) (p k) := by
    rw [hpk]; exact xc_of (hPX pn (List.mem_of_mem_getLast? hn)).2
      ((hYc pn (List.mem_of_mem_getLast? hn)).mpr rfl)
  have yn : ∀ t, t < k → ¬ XC G (yf Y) (p t) := by
    intro t htk hh
    have := (hYc _ (hpmem t htk.le)).mp (xc_iff.mp hh).2
    rw [← hpk] at this
    have := hp.inj t k htk.le le_rfl this; omega
  have hkev : Even k := heven
  by_cases hk2 : k = 2
  · 
    right; right
    have hp' : IP G p 2 := hk2 ▸ hp
    obtain ⟨LQ, q, LR, r, hq, hLQ, hq0, hqL, hqX, hr, hLR, hr0, hrL, hrY, hpar⟩ :=
      core2 hG acX acY disj comp hp' (fun t ht => pX t (by omega)) (fun t ht => pY t (by omega))
        x0 (fun t h0 ht => xn t h0 (by omega)) (hk2 ▸ yk) (fun t ht => yn t (by omega))
    refine ⟨by omega, (List.range (LQ + 1)).map q, (List.range (LR + 1)).map r, p 1, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), hpget 1 (by omega)]
    · refine pathVia_of_IP hq hq0 (by rw [hqL, ← hpk, hk2]) (fun t h0 ht => ?_)
      exact mem_yf.mp (hqX t h0 ht)
    · exact pathVia_of_IP hr (by rw [hr0, hp0]) hrL (fun t h0 ht => mem_yf.mp (hrY t h0 ht))
    · simpa using hpar
  have hk4 : 4 ≤ k := by obtain ⟨r, hr⟩ := hkev; omega
  have hS : TB29.Setup G (yf X) (yf Y) p k :=
    ⟨hG, acX, acY, disj, comp, hp, hk4, hkev, pX, pY, x0, xn, yk, yn⟩
  rcases hS.core with ⟨a, ha, b, hb, hnab, hA, hB⟩ | ⟨a, ha, b, hb, hnab, hA, hB⟩
  · left
    refine ⟨by omega, a, mem_yf.mp ha, b, mem_yf.mp hb, hnab, ?_⟩
    have hab : a ≠ b := by
      intro he; subst he
      have := (hA 1 (by omega) (by omega)).mpr rfl
      rw [hB 1 (by omega) (by omega)] at this; omega
    refine ip_wrap (ip_tail hP hpos) ?_ ?_ hab hnab (fun i hi => ?_) (fun i hi => ?_)
    · intro hm; exact (hPX a (List.mem_of_mem_tail hm)).1 (mem_yf.mp ha)
    · intro hm; exact (hPX b (List.mem_of_mem_tail hm)).1 (mem_yf.mp hb)
    · simp only [List.length_tail] at hi
      rw [List.getElem_tail, hpget _ (by omega), hA (i + 1) (by omega) (by omega)]; omega
    · simp only [List.length_tail] at hi ⊢
      rw [List.getElem_tail, hpget _ (by omega), hB (i + 1) (by omega) (by omega)]
  · right; left
    refine ⟨by omega, a, mem_yf.mp ha, b, mem_yf.mp hb, hnab, ?_⟩
    have hab : a ≠ b := by
      intro he; subst he
      have := (hA 0 (by omega)).mpr rfl
      rw [hB 0 (by omega)] at this; omega
    refine ip_wrap (ip_dropLast hP hpos) ?_ ?_ hab hnab (fun i hi => ?_) (fun i hi => ?_)
    · intro hm; exact (hPX a (List.mem_of_mem_dropLast hm)).2 (mem_yf.mp ha)
    · intro hm; exact (hPX b (List.mem_of_mem_dropLast hm)).2 (mem_yf.mp hb)
    · simp only [List.length_dropLast] at hi
      rw [List.getElem_dropLast, hpget _ (by omega), hA i (by omega)]
    · simp only [List.length_dropLast] at hi ⊢
      rw [List.getElem_dropLast, hpget _ (by omega), hB i (by omega)]
end Final
section Unb
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem wrap_mem {M : List V} {a b w : V} (hw : w ∈ a :: (M ++ [b])) (ha : w ≠ a) (hb : w ≠ b) :
    w ∈ M := by
  simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hw; tauto
theorem wrap_len {M : List V} {a b : V} : (a :: (M ++ [b])).length - 1 = M.length + 1 := by
  simp
theorem anti_unb {G : SimpleGraph V} {Q : List V} {u v : V} {Z A : Set V}
    (hQ : IsPathVia Gᶜ Q u v Z) (hodd : Odd (Q.length - 1)) (hu : u ∈ A) (hv : v ∈ A)
    (huv : G.Adj u v) : ¬ IsBalanced G A Z := by
  intro hB
  obtain ⟨hQi, hQh, hQl, hQint⟩ := hQ
  exact hB.2 Q u v hQi hodd hQh hQl hu hv huv
    (fun w hw hwu hwv => hQint (mem_interior hQi.2.1 hQh hQl hw hwu hwv))
theorem l29u (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (hpos : 2 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1) (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = pn) :
    ¬ IsBalanced G {v | v ∈ P.tail} X ∨ ¬ IsBalanced G {v | v ∈ P.dropLast} Y := by
  have hodd : Odd P.length := by
    obtain ⟨r, hr⟩ := heven; exact ⟨r, by omega⟩
  rcases l29 G hG X Y hXY hXn hYn hX hY hXYc P hP hPX heven hpos p1 pn h1 hn hXc hYc with
    ⟨_, a, ha, b, hb, hab, hw⟩ | ⟨_, a, ha, b, hb, hab, hw⟩ | ⟨h3, Q, R, p2, h2, hQ, hR, hpar⟩
  · left; intro hB
    refine hB.1 _ a b hw ?_ rfl ?_ ha hb hab (fun w hw' hwa hwb => wrap_mem hw' hwa hwb)
    · rw [wrap_len, List.length_tail]; obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
    · rw [← List.cons_append, List.getLast?_append]; simp
  · right; intro hB
    refine hB.1 _ a b hw ?_ rfl ?_ ha hb hab (fun w hw' hwa hwb => wrap_mem hw' hwa hwb)
    · rw [wrap_len, List.length_dropLast]; obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
    · rw [← List.cons_append, List.getLast?_append]; simp
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, P = [a, b, c] := by
      match P, h3 with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at h1
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hn
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1 hn h2
    have hab : G.Adj a b := (hP.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
    have hbc : G.Adj b c := (hP.2.2 ⟨1, by simp⟩ ⟨2, by simp⟩).mpr (by simp)
    by_cases hq : Odd (Q.length - 1)
    · left; exact anti_unb hQ hq (by simp) (by simp) hbc
    · right; exact anti_unb hR (by tauto) (by simp) (by simp) hab
end Unb
section T0
variable {V : Type*}
theorem rim_three {H : SimpleGraph V} {d : ℕ → V} {L : ℕ} (hd : RimHole H d L) {a b c e : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (he : e < L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : H.Adj (d e) (d a)) (h2 : H.Adj (d e) (d b)) (h3 : H.Adj (d e) (d c)) : False := by
  rw [hd.adj_lt he ha] at h1
  rw [hd.adj_lt he hb] at h2
  rw [hd.adj_lt he hc] at h3
  have := hd.four
  omega
theorem rim_no_c4 {H : SimpleGraph V} {d : ℕ → V} {L : ℕ} (hd : RimHole H d L) (h5 : 5 ≤ L)
    {p q x y : ℕ} (hp : p < L) (hq : q < L) (hx : x < L) (hy : y < L) (hpq : p ≠ q) (hxy : x ≠ y)
    (h1 : H.Adj (d p) (d x)) (h2 : H.Adj (d p) (d y)) (h3 : H.Adj (d q) (d x))
    (h4 : H.Adj (d q) (d y)) : False := by
  rw [hd.adj_lt hp hx] at h1
  rw [hd.adj_lt hp hy] at h2
  rw [hd.adj_lt hq hx] at h3
  rw [hd.adj_lt hq hy] at h4
  omega
theorem divt (f : ℕ → ℕ) (a : ℕ) :
    ∀ m, (∀ j, a ≤ j → j < a + m → (f (j + 1) + 1 = f j ∨ f j + 1 = f (j + 1))) →
      ∀ i, (f a ≤ i ∧ i ≤ f (a + m)) ∨ (f (a + m) ≤ i ∧ i ≤ f a) →
      ∃ j, a ≤ j ∧ j ≤ a + m ∧ f j = i := by
  intro m
  induction m with
  | zero => intro _ i hi; simp only [Nat.add_zero] at hi; exact ⟨a, le_rfl, by omega, by omega⟩
  | succ m ih =>
    intro hs i hi
    have hs' : ∀ j, a ≤ j → j < a + m → (f (j + 1) + 1 = f j ∨ f j + 1 = f (j + 1)) :=
      fun j h1 h2 => hs j h1 (by omega)
    have hlast := hs (a + m) (by omega) (by omega)
    by_cases hfi : f (a + (m + 1)) = i
    · exact ⟨a + (m + 1), by omega, le_rfl, hfi⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih hs' i (by rw [show a + (m + 1) = a + m + 1 by omega] at hi hfi; omega)
      exact ⟨j, h1, by omega, h3⟩
theorem hat_case {G2 : SimpleGraph V} {c : ℕ → V} {n : ℕ} {X : Set V} (hn6 : 6 ≤ n)
    (hcinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hG2C : ∀ i j, i < n → j < n → (G2.Adj (c i) (c j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hcX : ∀ i, i < n → c i ∉ X)
    (hS : ∀ x y, G2.Adj x y → (∃ i, i < n ∧ c i = x) ∨ x ∈ X)
    (hXu : ∀ x ∈ X, G2.Adj x (c 0)) (hXv : ∀ x ∈ X, G2.Adj x (c (n - 1)))
    {d : ℕ → V} {L : ℕ} (hd : RimHole G2 d L) (hL5 : 5 ≤ L) {pu pv : ℕ} (hpu : pu < L)
    (hpv : pv < L) (hdu : d pu = c 0) (hdv : d pv = c (n - 1)) :
    ∃ x ∈ X, (∃ t, t < L ∧ d t = x) ∧ ∀ i, 0 < i → i < n - 1 → ¬ G2.Adj x (c i) := by
  classical
  have hmemS : ∀ t, (∃ i, i < n ∧ c i = d t) ∨ d t ∈ X := by
    intro t
    have : G2.Adj (d t) (d (t + 1)) := by rw [hd.adj]; left; rfl
    exact hS _ _ this
  have hex : ∃ t, t < L ∧ d t ∈ X := by
    by_contra hno
    push Not at hno
    have hC : ∀ t, ∃ i, i < n ∧ c i = d t := by
      intro t
      rcases hmemS t with h | h
      · exact h
      · exfalso; rw [← hd.mod t] at h; exact hno _ (Nat.mod_lt _ (by omega)) h
    choose pos hpos hcpos using hC
    obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image (Finset.range L) pos ⟨0, by simp; omega⟩
    rw [Finset.mem_range] at ht0
    have hstep : ∀ s t, s < L → t < L → G2.Adj (d s) (d t) → (pos s + 1 = pos t ∨ pos t + 1 = pos s) := by
      intro s t _ _ h
      rw [← hcpos s, ← hcpos t, hG2C _ _ (hpos s) (hpos t)] at h; exact h
    set t1 := (t0 + 1) % L
    set t2 := (t0 + L - 1) % L
    have ht1 : t1 < L := Nat.mod_lt _ (by omega)
    have ht2 : t2 < L := Nat.mod_lt _ (by omega)
    have a1 : G2.Adj (d t0) (d t1) := by
      rw [hd.adj_lt ht0 ht1]; simp only [t1]
      rcases Nat.lt_or_ge (t0 + 1) L with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show t0 + 1 = L by omega, Nat.mod_self]; omega
    have a2 : G2.Adj (d t0) (d t2) := by
      rw [hd.adj_lt ht0 ht2]; simp only [t2]
      rcases Nat.eq_zero_or_pos t0 with h | h
      · subst h; rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show t0 + L - 1 = (t0 - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have m1 := hmax t1 (Finset.mem_range.mpr ht1)
    have m2 := hmax t2 (Finset.mem_range.mpr ht2)
    have s1 := hstep _ _ ht0 ht1 a1
    have s2 := hstep _ _ ht0 ht2 a2
    have heq : pos t1 = pos t2 := by omega
    have hdd : d t1 = d t2 := by rw [← hcpos t1, ← hcpos t2, heq]
    have := hd.inj_lt ht1 ht2 hdd
    have e1 : t1 = (if t0 + 1 = L then 0 else t0 + 1) := by
      simp only [t1]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have e2 : t2 = (if t0 = 0 then L - 1 else t0 - 1) := by
      simp only [t2]; split_ifs with h
      · subst h; rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [show t0 + L - 1 = (t0 - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at this
    split_ifs at this <;> omega
  obtain ⟨tx, htx, hxX⟩ := hex
  refine ⟨d tx, hxX, ⟨tx, htx, rfl⟩, ?_⟩
  have hu_ne : ∀ t, t < L → d t ∈ X → t = tx := by
    intro t ht hX'
    by_contra hne
    have hpuv : pu ≠ pv := by
      intro h; rw [h, hdv] at hdu; have := hcinj _ _ (by omega) (by omega) hdu; omega
    exact rim_no_c4 hd hL5 hpu hpv ht htx hpuv hne (hdu ▸ (hXu _ hX').symm)
      (hdu ▸ (hXu _ hxX).symm) (hdv ▸ (hXv _ hX').symm) (hdv ▸ (hXv _ hxX).symm)
  have hpuv : pu ≠ pv := by
    intro h; rw [h, hdv] at hdu; have := hcinj _ _ (by omega) (by omega) hdu; omega
  have hxu : tx ≠ pu := fun h => hcX 0 (by omega) (hdu ▸ h ▸ hxX)
  have hxv : tx ≠ pv := fun h => hcX (n - 1) (by omega) (hdv ▸ h ▸ hxX)
  intro i hi0 hin hadj
  by_cases hinD : ∃ t, t < L ∧ d t = c i
  · obtain ⟨ti, hti, hdi⟩ := hinD
    have h1 : ti ≠ pu := fun h => by rw [h, hdu] at hdi; have := hcinj _ _ (by omega) (by omega) hdi; omega
    have h2 : ti ≠ pv := fun h => by rw [h, hdv] at hdi; have := hcinj _ _ (by omega) (by omega) hdi; omega
    exact rim_three hd hpu hpv hti htx hpuv (Ne.symm h1) (Ne.symm h2)
      (hdu ▸ hXu _ hxX) (hdv ▸ hXv _ hxX) (hdi ▸ hadj)
  · push Not at hinD
    have hd' := hd.shift tx
    set e : ℕ → V := fun t => d (tx + t) with hedef
    have he0 : e 0 = d tx := by simp [hedef]
    have heC : ∀ t, 0 < t → t < L → ∃ j, j < n ∧ c j = e t := by
      intro t h1 h2
      rcases hmemS (tx + t) with h | h
      · exact h
      · exfalso
        have := hu_ne ((tx + t) % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact h)
        have h3 : (tx + t) % L = tx := this
        rcases Nat.lt_or_ge (tx + t) L with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at h3; omega
        · rw [show tx + t = (tx + t - L) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h3; omega
    have hpos_of : ∀ p, p < L → ∃ s, s < L ∧ e s = d p := by
      intro p hp
      refine ⟨(p + L - tx) % L, Nat.mod_lt _ (by omega), ?_⟩
      show d (tx + (p + L - tx) % L) = d p
      rw [← hd.mod (tx + (p + L - tx) % L), Nat.add_mod_mod, show tx + (p + L - tx) = p + L by omega,
        Nat.add_mod_right, hd.mod]
    obtain ⟨su, hsu, heu⟩ := hpos_of pu hpu
    obtain ⟨sv, hsv, hev⟩ := hpos_of pv hpv
    have hxu' : G2.Adj (e 0) (e su) := by rw [he0, heu, hdu]; exact hXu _ hxX
    have hxv' : G2.Adj (e 0) (e sv) := by rw [he0, hev, hdv]; exact hXv _ hxX
    rw [hd'.adj_lt (by omega) hsu] at hxu'
    rw [hd'.adj_lt (by omega) hsv] at hxv'
    have hsuv : su ≠ sv := by
      intro h; rw [h, hev, hdv] at heu; rw [hdu] at heu
      have := hcinj _ _ (by omega) (by omega) heu; omega
    choose! pos hpos hcpos using heC
    have hstep : ∀ t, 1 ≤ t → t < 1 + (L - 2) → (pos (t + 1) + 1 = pos t ∨ pos t + 1 = pos (t + 1)) := by
      intro t h1 h2
      have hadj' : G2.Adj (e t) (e (t + 1)) := by rw [hd'.adj_lt (by omega) (by omega)]; omega
      rw [← hcpos t (by omega) (by omega), ← hcpos (t + 1) (by omega) (by omega),
        hG2C _ _ (hpos t (by omega) (by omega)) (hpos (t + 1) (by omega) (by omega))] at hadj'
      omega
    have hp1 : pos 1 = 0 ∨ pos 1 = n - 1 := by
      have h1 := hcpos 1 (by omega) (by omega)
      rcases (show su = 1 ∨ sv = 1 by omega) with h | h
      · left; rw [show e 1 = c 0 by subst h; rw [heu, hdu]] at h1
        exact hcinj _ _ (hpos 1 (by omega) (by omega)) (by omega) h1
      · right; rw [show e 1 = c (n - 1) by subst h; rw [hev, hdv]] at h1
        exact hcinj _ _ (hpos 1 (by omega) (by omega)) (by omega) h1
    have hpL : pos (L - 1) = 0 ∨ pos (L - 1) = n - 1 := by
      have h1 := hcpos (L - 1) (by omega) (by omega)
      rcases (show su = L - 1 ∨ sv = L - 1 by omega) with h | h
      · left; rw [show e (L - 1) = c 0 by subst h; rw [heu, hdu]] at h1
        exact hcinj _ _ (hpos _ (by omega) (by omega)) (by omega) h1
      · right; rw [show e (L - 1) = c (n - 1) by subst h; rw [hev, hdv]] at h1
        exact hcinj _ _ (hpos _ (by omega) (by omega)) (by omega) h1
    have hdiff : pos 1 ≠ pos (L - 1) := by
      intro h
      have := congrArg c h
      rw [hcpos 1 (by omega) (by omega), hcpos (L - 1) (by omega) (by omega)] at this
      have := hd'.inj_lt (by omega) (by omega) this
      omega
    obtain ⟨j, hj1, hj2, hj3⟩ := divt pos 1 (L - 2) hstep i (by
      rw [show 1 + (L - 2) = L - 1 by omega]; omega)
    have := hcpos j (by omega) (by omega)
    rw [hj3] at this
    exact hinD ((tx + j) % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact this.symm)
theorem antihole_case {G2 : SimpleGraph V} {c : ℕ → V} {n : ℕ} {X : Set V} (hn6 : 6 ≤ n)
    (hcinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hG2C : ∀ i j, i < n → j < n → (G2.Adj (c i) (c j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hS : ∀ x y, G2.Adj x y → (∃ i, i < n ∧ c i = x) ∨ x ∈ X)
    (hXu : ∀ x ∈ X, G2.Adj x (c 0)) (hXv : ∀ x ∈ X, G2.Adj x (c (n - 1)))
    {d : ℕ → V} {L : ℕ} (hd : RimHole G2ᶜ d L) (hL5 : 5 ≤ L) {pu pv : ℕ} (hpu : pu < L)
    (hpv : pv < L) (hdu : d pu = c 0) (hdv : d pv = c (n - 1)) : False := by
  have hd' := hd.shift pu
  set e : ℕ → V := fun t => d (pu + t) with hedef
  have he0 : e 0 = c 0 := by simp [hedef, hdu]
  set sv := (pv + L - pu) % L with hsvdef
  have hsv : sv < L := Nat.mod_lt _ (by omega)
  have hev : e sv = c (n - 1) := by
    show d (pu + (pv + L - pu) % L) = c (n - 1)
    rw [← hd.mod (pu + (pv + L - pu) % L), Nat.add_mod_mod, show pu + (pv + L - pu) = pv + L by omega,
      Nat.add_mod_right, hd.mod, hdv]
  have huv : G2ᶜ.Adj (e 0) (e sv) := by
    rw [he0, hev, SimpleGraph.compl_adj]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hcinj _ _ (by omega) (by omega) h; omega
    · rw [hG2C _ _ (by omega) (by omega)] at h; omega
  rw [hd'.adj_lt (by omega) hsv] at huv
  have hg : ∀ x y, x ≠ y → ¬ G2ᶜ.Adj x y → G2.Adj x y := by
    intro x y hxy h; rw [SimpleGraph.compl_adj] at h; push Not at h; exact h hxy
  obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, n1, n2, n3⟩ : ∃ a b, a < L ∧ b < L ∧
      G2ᶜ.Adj (e 0) (e a) ∧ G2ᶜ.Adj (e sv) (e b) ∧ ¬ G2ᶜ.Adj (e 0) (e b) ∧
      ¬ G2ᶜ.Adj (e sv) (e a) ∧ ¬ G2ᶜ.Adj (e a) (e b) ∧ e 0 ≠ e b ∧ e sv ≠ e a ∧ e a ≠ e b := by
    have key : ∀ a b, a < L → b < L → a ≠ 0 → b ≠ 0 → a ≠ sv → b ≠ sv → a ≠ b →
        (0 + 1 = a ∨ a + 1 = 0 ∨ (0 + 1 = L ∧ a = 0) ∨ (a + 1 = L ∧ 0 = 0)) →
        (sv + 1 = b ∨ b + 1 = sv ∨ (sv + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ sv = 0)) →
        ¬ (0 + 1 = b ∨ b + 1 = 0 ∨ (0 + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ 0 = 0)) →
        ¬ (sv + 1 = a ∨ a + 1 = sv ∨ (sv + 1 = L ∧ a = 0) ∨ (a + 1 = L ∧ sv = 0)) →
        ¬ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ a = 0)) →
        ∃ a b, a < L ∧ b < L ∧
        G2ᶜ.Adj (e 0) (e a) ∧ G2ᶜ.Adj (e sv) (e b) ∧ ¬ G2ᶜ.Adj (e 0) (e b) ∧
        ¬ G2ᶜ.Adj (e sv) (e a) ∧ ¬ G2ᶜ.Adj (e a) (e b) ∧ e 0 ≠ e b ∧ e sv ≠ e a ∧ e a ≠ e b := by
      intro a b ha hb ha0 hb0 hasv hbsv hab k1 k2 k3 k4 k5
      refine ⟨a, b, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd'.adj_lt (by omega) ha]; exact k1
      · rw [hd'.adj_lt hsv hb]; exact k2
      · rw [hd'.adj_lt (by omega) hb]; exact k3
      · rw [hd'.adj_lt hsv ha]; exact k4
      · rw [hd'.adj_lt ha hb]; exact k5
      · intro h; exact hb0 (hd'.inj_lt (by omega) hb h).symm
      · intro h; exact hasv (hd'.inj_lt hsv ha h).symm
      · intro h; exact hab (hd'.inj_lt ha hb h)
    rcases (show sv = 1 ∨ sv = L - 1 by omega) with h | h
    · exact key (L - 1) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key 1 (L - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [he0] at h1 h3 n1
  rw [hev] at h2 h4 n2
  have gA : G2.Adj (c (n - 1)) (e a) := hg _ _ n2 h4
  have gB : G2.Adj (c 0) (e b) := hg _ _ n1 h3
  have gAB : G2.Adj (e a) (e b) := hg _ _ n3 h5
  have naX : e a ∉ X := fun hX' => by
    rw [SimpleGraph.compl_adj] at h1; exact h1.2 (hXu _ hX').symm
  have nbX : e b ∉ X := fun hX' => by
    rw [SimpleGraph.compl_adj] at h2; exact h2.2 (hXv _ hX').symm
  obtain ⟨ia, hia, hca⟩ := (hS _ _ gA.symm).resolve_right naX
  obtain ⟨ib, hib, hcb⟩ := (hS _ _ gB.symm).resolve_right nbX
  rw [← hca, hG2C _ _ (by omega) hia] at gA
  rw [← hcb, hG2C _ _ (by omega) hib] at gB
  rw [← hca, ← hcb, hG2C _ _ hia hib] at gAB
  omega
end T0
section C11
variable {V : Type*} [Fintype V] [DecidableEq V]
def N3 (X : Finset V) (p : ℕ → V) (k : ℕ) : Set V := {v | v ∈ X ∨ v = p 0 ∨ v = p k}
theorem N3_sub {X : Finset V} {p : ℕ → V} {k : ℕ} : N3 X p k ⊆ SS X p k := by
  rintro v (h | h | h)
  · exact Or.inl h
  · exact Or.inr ⟨0, Nat.zero_le _, h.symm⟩
  · exact Or.inr ⟨k, le_rfl, h.symm⟩
theorem anti_mem_gen {G : SimpleGraph V} {S N : Set V} (hNS : N ⊆ S) {y0 : V} {c : ℕ → V}
    {m : ℕ} (hc : RimHole (GP G S N y0)ᶜ c m) (hm5 : 5 ≤ m) (t : ℕ) (ht : c t ≠ y0) :
    c t ∈ S := by
  by_contra hS
  have hiso := GP_iso (G := G) ht hS (fun hh => hS (hNS hh))
  have hne : c t ≠ c (t + 2) := by
    intro he
    exact mod_ne (t := t) (d := 2) (by omega) (by omega) (hc.inj _ _ he).symm
  have hadj : (GP G S N y0)ᶜ.Adj (c t) (c (t + 2)) :=
    (SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hiso _⟩
  rw [hc.adj] at hadj
  rcases hadj with hh | hh
  · exact mod_ne (t := t + 1) (d := 1) (by omega) (by omega) hh.symm
  · exact mod_ne (t := t) (d := 3) (by omega) (by omega) hh
theorem GP_agree_p0 {G : SimpleGraph V} {S : Set V} {X : Finset V} {p : ℕ → V} {k : ℕ}
    {y0 u v : V} (hu : u ≠ p 0) (hv : v ≠ p 0) :
    (GP G S (NN X p k) y0).Adj u v ↔ (GP G S (N3 X p k) y0).Adj u v := by
  have e : ∀ w, w ≠ p 0 → (w ∈ NN X p k ↔ w ∈ N3 X p k) := by
    intro w hw
    show (w ∈ X ∨ w = p k) ↔ (w ∈ X ∨ w = p 0 ∨ w = p k)
    tauto
  show (u ≠ v ∧ ((u = y0 ∧ v ∈ NN X p k) ∨ (v = y0 ∧ u ∈ NN X p k) ∨
    (u ≠ y0 ∧ v ≠ y0 ∧ G.Adj u v ∧ u ∈ S ∧ v ∈ S))) ↔
    (u ≠ v ∧ ((u = y0 ∧ v ∈ N3 X p k) ∨ (v = y0 ∧ u ∈ N3 X p k) ∨
    (u ≠ y0 ∧ v ≠ y0 ∧ G.Adj u v ∧ u ∈ S ∧ v ∈ S)))
  rw [e u hu, e v hv]
theorem GP_agree_y0 {G : SimpleGraph V} {S : Set V} {X : Finset V} {p : ℕ → V} {k : ℕ}
    {y0 u v : V} (hu : u ≠ y0) (hv : v ≠ y0) :
    (GP G S (NN X p k) y0).Adj u v ↔ (GP G S (N3 X p k) y0).Adj u v := by
  show (u ≠ v ∧ ((u = y0 ∧ v ∈ NN X p k) ∨ (v = y0 ∧ u ∈ NN X p k) ∨
    (u ≠ y0 ∧ v ≠ y0 ∧ G.Adj u v ∧ u ∈ S ∧ v ∈ S))) ↔
    (u ≠ v ∧ ((u = y0 ∧ v ∈ N3 X p k) ∨ (v = y0 ∧ u ∈ N3 X p k) ∨
    (u ≠ y0 ∧ v ≠ y0 ∧ G.Adj u v ∧ u ∈ S ∧ v ∈ S)))
  simp only [hu, hv, false_and, false_or]
theorem rim_pass {K K3 : SimpleGraph V} {d : ℕ → V} {L : ℕ} (hd : RimHole K d L) (hodd : Odd L)
    (hB : NoOdd K3) {u0 y0 : V}
    (hag : ∀ u v, (u ≠ u0 ∧ v ≠ u0) ∨ (u ≠ y0 ∧ v ≠ y0) → (K.Adj u v ↔ K3.Adj u v)) :
    (∃ a, a < L ∧ d a = u0) ∧ (∃ b, b < L ∧ d b = y0) := by
  have hL := hd.four
  by_contra hno
  rw [not_and_or] at hno
  refine rim_odd_false hB (rim_transfer hd (fun a b => hag _ _ ?_)) hodd
  rcases hno with hno | hno
  · left
    push Not at hno
    exact ⟨fun he => hno (a % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact he),
      fun he => hno (b % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact he)⟩
  · right
    push Not at hno
    exact ⟨fun he => hno (a % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact he),
      fun he => hno (b % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact he)⟩
theorem ipP' {G : SimpleGraph V} {X : Finset V} {p : ℕ → V} {k : ℕ} {y0 : V} (hip : IP G p k)
    (hpX : ∀ t, t ≤ k → p t ∉ X) (hpne : ∀ t, t ≤ k → p t ≠ y0) :
    IP (GP G (SS X p k) (NN X p k) y0) (fun t => if t ≤ k then p t else y0) (k + 1) := by
  set H := GP G (SS X p k) (NN X p k) y0 with hHdef
  have hpS : ∀ t, t ≤ k → p t ∈ SS X p k := fun t ht => Or.inr ⟨t, ht, rfl⟩
  set P' : ℕ → V := fun t => if t ≤ k then p t else y0 with hP'
  have hPl : ∀ t, t ≤ k → P' t = p t := fun t ht => by simp [hP', ht]
  have hPk : P' (k + 1) = y0 := by simp [hP']
  have hy0N : ∀ t, t ≤ k → (H.Adj (p t) y0 ↔ t = k) := by
    intro t ht
    rw [H.adj_comm, GP_y0 (hpne t ht)]
    constructor
    · rintro (hh | hh)
      · exact absurd hh (hpX t ht)
      · exact hip.inj t k ht le_rfl hh
    · intro hh; right; rw [hh]
  refine ⟨fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
  · by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
    · rw [hPl i hik, hPl j hjk] at he; exact hip.inj _ _ hik hjk he
    · rw [hPl i hik, show j = k + 1 by omega, hPk] at he; exact absurd he (hpne i hik)
    · rw [hPl j hjk, show i = k + 1 by omega, hPk] at he; exact absurd he.symm (hpne j hjk)
    · omega
  · by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
    · rw [hPl i hik, hPl j hjk, GP_off (hpne i hik) (hpne j hjk) (hpS i hik) (hpS j hjk)]
      exact hip.adj _ _ hik hjk
    · rw [hPl i hik, show j = k + 1 by omega, hPk, hy0N i hik]; omega
    · rw [hPl j hjk, show i = k + 1 by omega, hPk, H.adj_comm, hy0N j hjk]; omega
    · rw [show i = k + 1 by omega, show j = k + 1 by omega, hPk]
      simp only [SimpleGraph.irrefl, false_iff]; omega
theorem berge_gen {G : SimpleGraph V} {X : Finset V} {p : ℕ → V} {k : ℕ} {y0 : V}
    (hacX : AC G X) (hip : IP G p k) (hk4 : 4 ≤ k) (hev : Even k) (hpX : ∀ t, t ≤ k → p t ∉ X)
    (hx0 : XC G X (p 0)) (hxn : ∀ t, 0 < t → t ≤ k → ¬ XC G X (p t))
    (hpne : ∀ t, t ≤ k → p t ≠ y0) (hy0X : y0 ∉ X)
    (hB : IsBerge (GP G (SS X p k) (NN X p k) y0)) : Out1 G X p k := by
  set H := GP G (SS X p k) (NN X p k) y0 with hHdef
  have hpS : ∀ t, t ≤ k → p t ∈ SS X p k := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hxne : ∀ x ∈ X, x ≠ y0 := fun x hx he => hy0X (he ▸ hx)
  have hxS : ∀ x ∈ X, x ∈ SS X p k := fun x hx => Or.inl hx
  set P' : ℕ → V := fun t => if t ≤ k then p t else y0 with hP'
  have hPl : ∀ t, t ≤ k → P' t = p t := fun t ht => by simp [hP', ht]
  have hPk : P' (k + 1) = y0 := by simp [hP']
  have hIP : IP H P' (k + 1) := ipP' hip hpX hpne
  have hAC : AC H X := ⟨hacX.1, fun a ha b hb => (hacX.2 a ha b hb).mono (fun u v huv => by
    obtain ⟨hc, hu, hv⟩ := huv
    refine ⟨?_, hu, hv⟩
    rw [SimpleGraph.compl_adj] at hc ⊢
    rw [GP_off (hxne u hu) (hxne v hv) (hxS u hu) (hxS v hv)]
    exact hc)⟩
  have hodd : Odd (k + 1) := by obtain ⟨r, hr⟩ := hev; exact ⟨r, by omega⟩
  have hPX : ∀ i, i ≤ k + 1 → P' i ∉ X := by
    intro i hi
    by_cases hik : i ≤ k
    · rw [hPl i hik]; exact hpX i hik
    · rw [show i = k + 1 by omega, hPk]; exact hy0X
  have hxcT : ∀ t, t ≤ k → XC H X (p t) → XC G X (p t) := fun t ht hh =>
    ⟨hh.1, fun x hx => (GP_off (hpne t ht) (hxne x hx) (hpS t ht) (hxS x hx)).mp (hh.2 x hx)⟩
  have h0 : XC H X (P' 0) := by
    rw [hPl 0 (by omega)]
    exact ⟨hx0.1, fun x hx =>
      (GP_off (hpne 0 (by omega)) (hxne x hx) (hpS 0 (by omega)) (hxS x hx)).mpr (hx0.2 x hx)⟩
  have hk1 : XC H X (P' (k + 1)) := by
    rw [hPk]
    exact ⟨hy0X, fun x hx => (GP_y0 (hxne x hx)).mpr (Or.inl hx)⟩
  rcases wonderful hB hAC (k + 1) P' hIP hodd hPX h0 hk1 with
    ⟨i, hi, h1, h2⟩ | ⟨h5, a, b, haX, hbX, hab, hnab, hA, hB'⟩ | ⟨h3, -⟩
  · exfalso
    rw [hPl i (by omega)] at h1
    have hi0 : i = 0 := by
      by_contra hne
      exact hxn i (by omega) (by omega) (hxcT i (by omega) h1)
    subst hi0
    rw [hPl 1 (by omega)] at h2
    exact hxn 1 (by omega) (by omega) (hxcT 1 (by omega) h2)
  · refine ⟨a, haX, b, hbX, fun hh => hnab ((GP_off (hxne a haX) (hxne b hbX) (hxS a haX)
      (hxS b hbX)).mpr hh), fun t ht0 htk => ?_, fun t ht0 htk => ?_⟩
    · rw [← GP_off (hxne a haX) (hpne t htk) (hxS a haX) (hpS t htk) (N := NN X p k),
        ← hPl t htk, hA t (by omega)]
      omega
    · rw [← GP_off (hxne b hbX) (hpne t htk) (hxS b hbX) (hpS t htk) (N := NN X p k),
        ← hPl t htk, hB' t (by omega)]
      omega
  · omega
structure Setup11 (G : SimpleGraph V) (X Y : Finset V) (p : ℕ → V) (k : ℕ) : Prop where
  berge : IsBerge G
  acX : AC G X
  acY : AC G Y
  disj : ∀ v, v ∈ X → v ∉ Y
  comp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y
  ip : IP G p k
  k4 : 4 ≤ k
  ev : Even k
  pX : ∀ t, t ≤ k → p t ∉ X
  pY : ∀ t, t ≤ k → p t ∉ Y
  x0 : XC G X (p 0)
  xn : ∀ t, 0 < t → t ≤ k → ¬ XC G X (p t)
  yz : XC G Y (p 0)
  yk : XC G Y (p k)
  yn : ∀ t, 0 < t → t < k → ¬ XC G Y (p t)
namespace Setup11
variable {G : SimpleGraph V} {X Y : Finset V} {p : ℕ → V} {k : ℕ}
theorem SS_notY (h : Setup11 G X Y p k) {v : V} (hv : v ∈ SS X p k) : v ∉ Y := by
  rcases hv with hv | ⟨t, ht, rfl⟩
  · exact h.disj v hv
  · exact h.pY t ht
theorem N3_comp (h : Setup11 G X Y p k) {v : V} (hv : v ∈ N3 X p k) : ∀ y ∈ Y, G.Adj v y := by
  rcases hv with hv | rfl | rfl
  · exact h.comp v hv
  · exact h.yz.2
  · exact h.yk.2
theorem SS_not_N3 (h : Setup11 G X Y p k) {v : V} (hS : v ∈ SS X p k) (hN : v ∉ N3 X p k) :
    ∃ t, 0 < t ∧ t < k ∧ p t = v := by
  rcases hS with hv | ⟨t, ht, rfl⟩
  · exact absurd (Or.inl hv) hN
  · refine ⟨t, ?_, ?_, rfl⟩
    · rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact absurd (Or.inr (Or.inl (by rw [h0]))) hN
      · exact h0
    · rcases Nat.lt_or_ge t k with h1 | h1
      · exact h1
      · exact absurd (Or.inr (Or.inr (by rw [show t = k by omega]))) hN
theorem anti11 (h : Setup11 G X Y p k) {y0 : V} (hy0 : y0 ∈ Y) {c : ℕ → V} {m : ℕ}
    (hc : RimHole (GP G (SS X p k) (N3 X p k) y0)ᶜ c m) (hm : Odd m) : False := by
  set H := GP G (SS X p k) (N3 X p k) y0 with hHdef
  have hm5 : 5 ≤ m := by have := hc.four; obtain ⟨r, hr⟩ := hm; omega
  have hex : ∃ s, c s = y0 := by
    by_contra hno
    push Not at hno
    have hG : RimHole Gᶜ c m := rim_transfer hc (fun a b => by
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj,
        GP_off (hno a) (hno b) (anti_mem_gen N3_sub hc hm5 a (hno a))
          (anti_mem_gen N3_sub hc hm5 b (hno b))])
    exact rim_odd_false h.berge.2 hG hm
  obtain ⟨s, hs⟩ := hex
  have hd := hc.shift s
  set d : ℕ → V := fun t => c (s + t) with hddef
  have hd0 : d 0 = y0 := by simp [hddef, hs]
  have hdne : ∀ t, 0 < t → t < m → d t ≠ y0 := by
    intro t ht0 htm he
    have := hd.inj_lt htm (by omega : 0 < m) (he.trans hd0.symm)
    omega
  have hdS : ∀ t, 0 < t → t < m → d t ∈ SS X p k := fun t ht0 htm =>
    anti_mem_gen N3_sub hc hm5 (s + t) (hdne t ht0 htm)
  have hdY : ∀ t, 0 < t → t < m → d t ∉ Y := fun t ht0 htm => h.SS_notY (hdS t ht0 htm)
  have hnotN : ∀ t, 0 < t → t < m → (t = 1 ∨ t = m - 1) → d t ∉ N3 X p k := by
    intro t ht0 htm ht hN
    have hadj : Hᶜ.Adj (d 0) (d t) := by
      rw [hd.adj_lt (by omega) htm]; omega
    rw [SimpleGraph.compl_adj, hd0] at hadj
    exact hadj.2 ((GP_y0 (hdne t ht0 htm)).mpr hN)
  have hNint : ∀ t, 1 < t → t < m - 1 → d t ∈ N3 X p k := by
    intro t ht1 htm
    have hnadj : ¬ Hᶜ.Adj (d 0) (d t) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [SimpleGraph.compl_adj, hd0] at hnadj
    push Not at hnadj
    exact (GP_y0 (hdne t (by omega) (by omega))).mp
      (hnadj (fun e => hdne t (by omega) (by omega) e.symm))
  obtain ⟨iu, hiu0, hiu, hu⟩ := h.SS_not_N3 (hdS 1 (by omega) (by omega))
    (hnotN 1 (by omega) (by omega) (Or.inl rfl))
  obtain ⟨iv, hiv0, hiv, hv⟩ := h.SS_not_N3 (hdS (m - 1) (by omega) (by omega))
    (hnotN (m - 1) (by omega) (by omega) (Or.inr rfl))
  have huv : G.Adj (d 1) (d (m - 1)) := by
    have hnc : ¬ Hᶜ.Adj (d 1) (d (m - 1)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    have hne : d 1 ≠ d (m - 1) := fun he => by
      have := hd.inj_lt (by omega) (by omega) he; omega
    rw [SimpleGraph.compl_adj] at hnc
    push Not at hnc
    exact (GP_off (hdne 1 (by omega) (by omega)) (hdne (m - 1) (by omega) (by omega))
      (hdS 1 (by omega) (by omega)) (hdS (m - 1) (by omega) (by omega))).mp (hnc hne)
  have hiuv : iu + 1 = iv ∨ iv + 1 = iu := by
    rw [← hu, ← hv] at huv; exact (h.ip.adj _ _ hiu.le hiv.le).mp huv
  have hQ : IP Gᶜ (fun t => d (1 + t)) (m - 2) := by
    have := (hd.shift 1).ip (k := m - 2) (by omega)
    refine ip_transfer this (fun i j hi hj => ?_)
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj,
      GP_off (hdne (1 + i) (by omega) (by omega)) (hdne (1 + j) (by omega) (by omega))
        (hdS _ (by omega) (by omega)) (hdS _ (by omega) (by omega))]
  obtain ⟨L, r, hr, hL2, hr0, hrL, hrY⟩ := antipath_via h.acY
    (hdY 1 (by omega) (by omega)) (hdY (m - 1) (by omega) (by omega)) huv
    (Setup.notXC_ex (hdY 1 (by omega) (by omega)) (by rw [← hu]; exact h.yn iu hiu0 hiu))
    (Setup.notXC_ex (hdY (m - 1) (by omega) (by omega)) (by rw [← hv]; exact h.yn iv hiv0 hiv))
  have hevQ : Even (m - 2 + L) := hole_parity h.berge.2 hQ hr (by omega) hL2
    (by simp [hr0]) (by rw [hrL, show 1 + (m - 2) = m - 1 by omega])
    (fun t ht => hdY _ (by omega) (by omega)) hrY
    (fun t ht0 htm => h.N3_comp (hNint _ (by omega) (by omega)))
  have hLodd : Odd L := by
    obtain ⟨a, ha⟩ := hm; obtain ⟨b, hb⟩ := hevQ
    rw [Nat.odd_iff]; omega
  have key : ∀ z : V, (∀ y ∈ Y, G.Adj z y) → z ∉ Y → z ≠ d 1 → z ≠ d (m - 1) →
      ¬ G.Adj z (d 1) → ¬ G.Adj z (d (m - 1)) → False := by
    intro z hzY hzY' hz1 hz2 hn1 hn2
    have hz : ∀ t, t ≤ L → z ≠ r t := by
      intro t ht he
      by_cases ht0 : t = 0
      · subst ht0; rw [hr0] at he; exact hz1 he
      by_cases htL : t = L
      · subst htL; rw [hrL] at he; exact hz2 he
      exact hzY' (he ▸ hrY t (by omega) (by omega))
    have hev := apex_even h.berge.2 hr hL2 z hz
      (by rw [hr0, SimpleGraph.compl_adj]; exact ⟨hz1, hn1⟩)
      (by rw [hrL, SimpleGraph.compl_adj]; exact ⟨hz2, hn2⟩)
      (fun t ht0 htL hh => by
        rw [SimpleGraph.compl_adj] at hh
        exact hh.2 (hzY _ (hrY t ht0 htL)))
    exact (Nat.not_even_iff_odd.mpr hLodd) hev
  have hk4 := h.k4
  by_cases h2 : 2 ≤ iu ∧ 2 ≤ iv
  · refine key (p 0) h.yz.2 (h.pY 0 (by omega)) ?_ ?_ ?_ ?_
    · rw [← hu]; intro he; have := h.ip.inj _ _ (by omega) hiu.le he; omega
    · rw [← hv]; intro he; have := h.ip.inj _ _ (by omega) hiv.le he; omega
    · rw [← hu]; intro hh; have := (h.ip.adj _ _ (by omega) hiu.le).mp hh; omega
    · rw [← hv]; intro hh; have := (h.ip.adj _ _ (by omega) hiv.le).mp hh; omega
  · refine key (p k) h.yk.2 (h.pY k le_rfl) ?_ ?_ ?_ ?_
    · rw [← hu]; intro he; have := h.ip.inj _ _ le_rfl hiu.le he; omega
    · rw [← hv]; intro he; have := h.ip.inj _ _ le_rfl hiv.le he; omega
    · rw [← hu]; intro hh; have := (h.ip.adj _ _ le_rfl hiu.le).mp hh; omega
    · rw [← hv]; intro hh; have := (h.ip.adj _ _ le_rfl hiv.le).mp hh; omega
theorem hole11 (h : Setup11 G X Y p k) {y0 : V} (hy0 : y0 ∈ Y) {c : ℕ → V} {m : ℕ}
    (hc : RimHole (GP G (SS X p k) (N3 X p k) y0) c m) (hm : Odd m) (hm7 : 7 ≤ m) : False := by
  set H := GP G (SS X p k) (N3 X p k) y0 with hHdef
  have hmem : ∀ t, c t ≠ y0 → c t ∈ SS X p k := fun t ht =>
    GP_mem N3_sub ((hc.adj t (t + 1)).mpr (Or.inl rfl)) ht
  have hex : ∃ s, c s = y0 := by
    by_contra hno
    push Not at hno
    have hG : RimHole G c m := rim_transfer hc (fun a b =>
      GP_off (hno a) (hno b) (hmem a (hno a)) (hmem b (hno b)))
    exact rim_odd_false h.berge.1 hG hm
  obtain ⟨s, hs⟩ := hex
  have hd := hc.shift s
  set d : ℕ → V := fun t => c (s + t) with hddef
  have hd0 : d 0 = y0 := by simp [hddef, hs]
  have hdne : ∀ t, 0 < t → t < m → d t ≠ y0 := by
    intro t ht0 htm he
    have := hd.inj_lt htm (by omega : 0 < m) (he.trans hd0.symm)
    omega
  have hdS : ∀ t, 0 < t → t < m → d t ∈ SS X p k := fun t ht0 htm =>
    hmem (s + t) (hdne t ht0 htm)
  set ℓ := m - 2 with hℓ
  set q : ℕ → V := fun t => d (1 + t) with hqdef
  have hq : IP G q ℓ := by
    have := (hd.shift 1).ip (k := m - 2) (by omega)
    refine ip_transfer this (fun i j hi hj => ?_)
    exact GP_off (hdne (1 + i) (by omega) (by omega)) (hdne (1 + j) (by omega) (by omega))
        (hdS _ (by omega) (by omega)) (hdS _ (by omega) (by omega))
  have hqS : ∀ t, t ≤ ℓ → q t ∈ SS X p k := fun t ht => hdS (1 + t) (by omega) (by omega)
  have hqY : ∀ t, t ≤ ℓ → q t ∉ Y := fun t ht => h.SS_notY (hqS t ht)
  have hendN : ∀ t, (t = 0 ∨ t = ℓ) → q t ∈ N3 X p k := by
    intro t ht
    have hadj : H.Adj (d 0) (d (1 + t)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [hd0] at hadj
    exact (GP_y0 (hdne (1 + t) (by omega) (by omega))).mp hadj
  have hintN : ∀ t, 0 < t → t < ℓ → q t ∉ N3 X p k := by
    intro t ht0 htl hN
    have hnadj : ¬ H.Adj (d 0) (d (1 + t)) := by
      rw [hd.adj_lt (by omega) (by omega)]; omega
    rw [hd0] at hnadj
    exact hnadj ((GP_y0 (hdne (1 + t) (by omega) (by omega))).mpr hN)
  have hint : ∀ t, 0 < t → t < ℓ → ∃ j, 0 < j ∧ j < k ∧ p j = q t := fun t ht0 htl =>
    h.SS_not_N3 (hqS t htl.le) (hintN t ht0 htl)
  have hXC : ∀ t, (t = 0 ∨ t = ℓ) → XC G Y (q t) := fun t ht =>
    ⟨hqY t (by omega), h.N3_comp (hendN t ht)⟩
  have hnXC : ∀ t, 0 < t → t < ℓ → ¬ XC G Y (q t) := by
    intro t ht0 htl
    obtain ⟨j, hj0, hj, hjq⟩ := hint t ht0 htl
    rw [← hjq]; exact h.yn j hj0 hj
  have hℓodd : Odd ℓ := by obtain ⟨r, hr⟩ := hm; exact ⟨r - 1, by omega⟩
  rcases wonderful h.berge h.acY ℓ q hq hℓodd hqY (hXC 0 (Or.inl rfl)) (hXC ℓ (Or.inr rfl)) with
    ⟨i, hi, h1, h2⟩ | ⟨h5, a, b, hl⟩ | ⟨h3, -⟩
  · by_cases hi0 : i = 0
    · subst hi0; exact hnXC 1 (by omega) (by omega) h2
    · exact hnXC i (by omega) hi h1
  rotate_left
  · omega
  have hR := leapPath_IP hq h5 hqY hl
  obtain ⟨haY, hbY, hab, hnab, hA, hB⟩ := hl
  set R := leapPath q ℓ a b with hRdef
  have hR0 : R 0 = a := leapPath_zero q ℓ a b
  have hRl : R ℓ = b := leapPath_last q (by omega) a b
  have hRm : ∀ t, 0 < t → t < ℓ → R t = q t := fun t h0 h1 => leapPath_mid q h0 h1 a b
  choose σ hσ using fun t => (show ∃ j, (0 < t ∧ t < ℓ) → 0 < j ∧ j < k ∧ p j = q t from by
    by_cases ht : 0 < t ∧ t < ℓ
    · obtain ⟨j, hj⟩ := hint t ht.1 ht.2; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun hh => absurd hh ht⟩)
  have hσ0 : ∀ t, 0 < t → t < ℓ → 0 < σ t := fun t a b => (hσ t ⟨a, b⟩).1
  have hσk : ∀ t, 0 < t → t < ℓ → σ t < k := fun t a b => (hσ t ⟨a, b⟩).2.1
  have hσq : ∀ t, 0 < t → t < ℓ → p (σ t) = q t := fun t a b => (hσ t ⟨a, b⟩).2.2
  have hmono := mono_of_steps σ (ℓ - 1) (by omega)
    (fun t ht1 htL => by
      have hh := (hq.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl)
      rw [← hσq t (by omega) (by omega), ← hσq (t + 1) (by omega) (by omega)] at hh
      have := (h.ip.adj _ _ (hσk t (by omega) (by omega)).le
        (hσk (t + 1) (by omega) (by omega)).le).mp hh
      omega)
    (fun t t' ht1 htL ht1' htL' he => by
      have hh : q t = q t' := by
        rw [← hσq t (by omega) (by omega), ← hσq t' (by omega) (by omega), he]
      exact hq.inj t t' (by omega) (by omega) hh)
  have hkev := h.ev
  have hside : (∀ t, 0 < t → t < ℓ → 2 ≤ σ t) ∨ (∀ t, 0 < t → t < ℓ → σ t + 2 ≤ k) := by
    by_contra hno
    rw [not_or] at hno
    obtain ⟨hn1, hn2⟩ := hno
    push Not at hn1 hn2
    obtain ⟨t1, h10, h1l, h1⟩ := hn1
    obtain ⟨t2, h20, h2l, h2⟩ := hn2
    have a1 := hσ0 t1 h10 h1l; have a2 := hσk t2 h20 h2l
    have b1 := hσ0 1 (by omega) (by omega); have b2 := hσk 1 (by omega) (by omega)
    have c1 := hσ0 (ℓ - 1) (by omega) (by omega); have c2 := hσk (ℓ - 1) (by omega) (by omega)
    obtain ⟨r1, hr1⟩ := hkev; obtain ⟨r2, hr2⟩ := hℓodd
    rcases hmono with hinc | hdec
    · have e1 := hinc t1 (by omega) (by omega); have e2 := hinc t2 (by omega) (by omega)
      have e3 := hinc (ℓ - 1) (by omega) le_rfl
      omega
    · have e1 := hdec t1 (by omega) (by omega); have e2 := hdec t2 (by omega) (by omega)
      have e3 := hdec (ℓ - 1) (by omega) le_rfl
      omega
  have key : ∀ z : V, (∀ y ∈ Y, G.Adj z y) → z ∉ Y → z ∈ N3 X p k →
      (∀ t, 0 < t → t < ℓ → ¬ G.Adj z (q t)) → False := by
    intro z hzY hzY' hzN hno
    have hz : ∀ t, t ≤ ℓ → z ≠ R t := by
      intro t ht he
      by_cases ht0 : t = 0
      · subst ht0; rw [hR0] at he; exact hzY' (he ▸ haY)
      by_cases htl : t = ℓ
      · subst htl; rw [hRl] at he; exact hzY' (he ▸ hbY)
      rw [hRm t (by omega) (by omega)] at he
      exact hintN t (by omega) (by omega) (he ▸ hzN)
    have hev := apex_even h.berge.1 hR (by omega) z hz
      (by rw [hR0]; exact hzY a haY) (by rw [hRl]; exact hzY b hbY)
      (fun t ht0 htl hh => by rw [hRm t ht0 htl] at hh; exact hno t ht0 htl hh)
    exact (Nat.not_even_iff_odd.mpr hℓodd) hev
  have hk4 := h.k4
  rcases hside with hs | hs
  · refine key (p 0) h.yz.2 (h.pY 0 (by omega)) (Or.inr (Or.inl rfl)) (fun t ht0 htl hh => ?_)
    rw [← hσq t ht0 htl] at hh
    have := (h.ip.adj _ _ (by omega) (hσk t ht0 htl).le).mp hh
    have := hs t ht0 htl; omega
  · refine key (p k) h.yk.2 (h.pY k le_rfl) (Or.inr (Or.inr rfl)) (fun t ht0 htl hh => ?_)
    rw [← hσq t ht0 htl] at hh
    have := (h.ip.adj _ _ le_rfl (hσk t ht0 htl).le).mp hh
    have := hs t ht0 htl; omega
end Setup11
end C11
section C11b
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Setup11
variable {G : SimpleGraph V} {X Y : Finset V} {p : ℕ → V} {k : ℕ}
theorem core11 (h : Setup11 G X Y p k) :
    (∃ x ∈ X, ∀ t, 0 < t → t ≤ k → ¬ G.Adj x (p t)) ∨ Out1 G X p k := by
  obtain ⟨y0, hy0⟩ := h.acY.1
  have hk4 := h.k4
  have hpne : ∀ t, t ≤ k → p t ≠ y0 := fun t ht he => h.pY t ht (he ▸ hy0)
  have hy0X : y0 ∉ X := fun hh => h.disj y0 hh hy0
  have hB3 : IsBerge (GP G (SS X p k) (N3 X p k) y0) := by
    by_contra hB
    unfold IsBerge at hB
    rw [not_and_or] at hB
    push Not at hB
    rcases hB with ⟨L, hL, hodd⟩ | ⟨L, hL, hodd⟩
    · have hc := rimHole_of_isHole hL y0
      rw [Nat.not_even_iff_odd] at hodd
      have h4 := hL.1
      by_cases h7 : 7 ≤ L.length
      · exact h.hole11 hy0 hc hodd h7
      · have h5 : L.length = 5 := by obtain ⟨r, hr⟩ := hodd; omega
        rw [h5] at hc
        exact h.anti11 hy0 (rim_five hc) ⟨2, rfl⟩
    · rw [Nat.not_even_iff_odd] at hodd
      exact h.anti11 hy0 (rimHole_of_isHole hL y0) hodd
  by_cases hB2 : IsBerge (GP G (SS X p k) (NN X p k) y0)
  · exact Or.inr (berge_gen h.acX h.ip h.k4 h.ev h.pX h.x0 h.xn hpne hy0X hB2)
  left
  set H2 := GP G (SS X p k) (NN X p k) y0 with hH2
  set H3 := GP G (SS X p k) (N3 X p k) y0 with hH3
  set P' : ℕ → V := fun t => if t ≤ k then p t else y0 with hP'
  have hPl : ∀ t, t ≤ k → P' t = p t := fun t ht => by simp [hP', ht]
  have hPk : P' (k + 2 - 1) = y0 := by simp [hP']
  have hP0 : P' 0 = p 0 := hPl 0 (by omega)
  have hIP : IP H2 P' (k + 1) := ipP' h.ip h.pX hpne
  have hpS : ∀ t, t ≤ k → p t ∈ SS X p k := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hxne : ∀ x ∈ X, x ≠ y0 := fun x hx he => hy0X (he ▸ hx)
  have hxS : ∀ x ∈ X, x ∈ SS X p k := fun x hx => Or.inl hx
  have hcinj : ∀ i j, i < k + 2 → j < k + 2 → P' i = P' j → i = j :=
    fun i j hi hj he => hIP.inj i j (by omega) (by omega) he
  have hG2C : ∀ i j, i < k + 2 → j < k + 2 → (H2.Adj (P' i) (P' j) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun i j hi hj => hIP.adj i j (by omega) (by omega)
  have hcX : ∀ i, i < k + 2 → P' i ∉ (X : Set V) := by
    intro i hi
    by_cases hik : i ≤ k
    · rw [hPl i hik]; exact h.pX i hik
    · rw [show P' i = y0 by simp [hP', hik]]; exact hy0X
  have hS : ∀ x y, H2.Adj x y → (∃ i, i < k + 2 ∧ P' i = x) ∨ x ∈ (X : Set V) := by
    intro x y hxy
    by_cases hx : x = y0
    · left; exact ⟨k + 1, by omega, by rw [hx]; simp [hP']⟩
    · rcases GP_mem NN_sub hxy hx with hX | ⟨t, ht, rfl⟩
      · right; exact hX
      · left; exact ⟨t, by omega, hPl t ht⟩
  have hXu : ∀ x ∈ (X : Set V), H2.Adj x (P' 0) := fun x hx => by
    rw [hP0, GP_off (hxne x hx) (hpne 0 (by omega)) (hxS x hx) (hpS 0 (by omega))]
    exact (h.x0.2 x hx).symm
  have hXv : ∀ x ∈ (X : Set V), H2.Adj x (P' (k + 2 - 1)) := fun x hx => by
    rw [hPk, H2.adj_comm, GP_y0 (hxne x hx)]; exact Or.inl hx
  have hag : ∀ u v, (u ≠ p 0 ∧ v ≠ p 0) ∨ (u ≠ y0 ∧ v ≠ y0) → (H2.Adj u v ↔ H3.Adj u v) := by
    rintro u v (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact GP_agree_p0 hu hv
    · exact GP_agree_y0 hu hv
  have hagc : ∀ u v, (u ≠ p 0 ∧ v ≠ p 0) ∨ (u ≠ y0 ∧ v ≠ y0) →
      (H2ᶜ.Adj u v ↔ H3ᶜ.Adj u v) := by
    intro u v huv
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, hag u v huv]
  unfold IsBerge at hB2
  rw [not_and_or] at hB2
  push Not at hB2
  rcases hB2 with ⟨L, hL, hodd⟩ | ⟨L, hL, hodd⟩
  · have hd := rimHole_of_isHole hL y0
    rw [Nat.not_even_iff_odd] at hodd
    have hL5 : 5 ≤ L.length := by have := hL.1; obtain ⟨r, hr⟩ := hodd; omega
    obtain ⟨⟨pu, hpu, hdu⟩, ⟨pv, hpv, hdv⟩⟩ := rim_pass hd hodd hB3.1 hag
    rw [← hP0] at hdu
    replace hdv : _ = P' (k + 2 - 1) := hdv.trans hPk.symm
    obtain ⟨x, hxX, -, hx⟩ := hat_case (X := (X : Set V)) (by omega) hcinj hG2C hcX hS hXu hXv
      hd hL5 hpu hpv hdu hdv
    refine ⟨x, hxX, fun t ht0 htk hadj => hx t ht0 (by omega) ?_⟩
    rw [hPl t htk, GP_off (hxne x hxX) (hpne t htk) (hxS x hxX) (hpS t htk)]
    exact hadj
  · have hd := rimHole_of_isHole hL y0
    rw [Nat.not_even_iff_odd] at hodd
    have hL5 : 5 ≤ L.length := by have := hL.1; obtain ⟨r, hr⟩ := hodd; omega
    obtain ⟨⟨pu, hpu, hdu⟩, ⟨pv, hpv, hdv⟩⟩ := rim_pass hd hodd hB3.2 hagc
    rw [← hP0] at hdu
    replace hdv : _ = P' (k + 2 - 1) := hdv.trans hPk.symm
    exact (antihole_case (X := (X : Set V)) (by omega) hcinj hG2C hS hXu hXv
      hd hL5 hpu hpv hdu hdv).elim
end Setup11
theorem l211 (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (h4 : 5 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1)
    (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = p1 ∨ v = pn) :
    (∃ x ∈ X, ∀ v ∈ P.tail, ¬ G.Adj x v) ∨
      (∃ x1 ∈ X, ∃ x2 ∈ X, ¬ G.Adj x1 x2 ∧ IsInducedPath G (x1 :: (P.tail ++ [x2]))) := by
  classical
  have hpos : 2 ≤ P.length := by omega
  have acX := ac_of_conn hXn hX
  have acY := ac_of_conn hYn hY
  set k := P.length - 1 with hk
  set p : ℕ → V := fun t => P.getD t p1 with hpdef
  have hp : IP G p k := IP_of_isInducedPath hP p1
  have hp0 : p 0 = p1 := getD_head h1
  have hpk : p k = pn := getD_last hn
  have hpmem : ∀ t, t ≤ k → p t ∈ P := fun t ht => getD_mem p1 (by omega)
  have hpget : ∀ t (h : t < P.length), P[t] = p t := fun t h => (getD_eq_getElem' p1 h).symm
  have disj : ∀ v, v ∈ yf X → v ∉ yf Y := by
    intro v hv hv'; rw [mem_yf] at hv hv'; exact Set.disjoint_left.mp hXY hv hv'
  have comp : ∀ x ∈ yf X, ∀ y ∈ yf Y, G.Adj x y := by
    intro x hx y hy; rw [mem_yf] at hx hy; exact hXYc x hx y hy
  have pX : ∀ t, t ≤ k → p t ∉ yf X := fun t ht => by rw [mem_yf]; exact (hPX _ (hpmem t ht)).1
  have pY : ∀ t, t ≤ k → p t ∉ yf Y := fun t ht => by rw [mem_yf]; exact (hPX _ (hpmem t ht)).2
  have x0 : XC G (yf X) (p 0) := by
    rw [hp0]; exact xc_of (hPX p1 (List.mem_of_mem_head? h1)).1
      ((hXc p1 (List.mem_of_mem_head? h1)).mpr rfl)
  have xn : ∀ t, 0 < t → t ≤ k → ¬ XC G (yf X) (p t) := by
    intro t ht0 htk hh
    have := (hXc _ (hpmem t htk)).mp (xc_iff.mp hh).2
    rw [← hp0] at this
    have := hp.inj t 0 htk (by omega) this; omega
  have yz : XC G (yf Y) (p 0) := by
    rw [hp0]; exact xc_of (hPX p1 (List.mem_of_mem_head? h1)).2
      ((hYc p1 (List.mem_of_mem_head? h1)).mpr (Or.inl rfl))
  have yk : XC G (yf Y) (p k) := by
    rw [hpk]; exact xc_of (hPX pn (List.mem_of_mem_getLast? hn)).2
      ((hYc pn (List.mem_of_mem_getLast? hn)).mpr (Or.inr rfl))
  have yn : ∀ t, 0 < t → t < k → ¬ XC G (yf Y) (p t) := by
    intro t ht0 htk hh
    rcases (hYc _ (hpmem t htk.le)).mp (xc_iff.mp hh).2 with he | he
    · rw [← hp0] at he; have := hp.inj t 0 htk.le (by omega) he; omega
    · rw [← hpk] at he; have := hp.inj t k htk.le le_rfl he; omega
  have hkev : Even k := heven
  have hk4 : 4 ≤ k := by omega
  have hS : Setup11 G (yf X) (yf Y) p k :=
    ⟨hG, acX, acY, disj, comp, hp, hk4, hkev, pX, pY, x0, xn, yz, yk, yn⟩
  rcases hS.core11 with ⟨x, hx, hxa⟩ | ⟨a, ha, b, hb, hnab, hA, hB⟩
  · left
    refine ⟨x, mem_yf.mp hx, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_tail] at hi
    rw [List.getElem_tail, hpget _ (by omega)]
    exact hxa (i + 1) (by omega) (by omega)
  · right
    refine ⟨a, mem_yf.mp ha, b, mem_yf.mp hb, hnab, ?_⟩
    have hab : a ≠ b := by
      intro he; subst he
      have := (hA 1 (by omega) (by omega)).mpr rfl
      rw [hB 1 (by omega) (by omega)] at this; omega
    refine ip_wrap (ip_tail hP hpos) ?_ ?_ hab hnab (fun i hi => ?_) (fun i hi => ?_)
    · intro hm; exact (hPX a (List.mem_of_mem_tail hm)).1 (mem_yf.mp ha)
    · intro hm; exact (hPX b (List.mem_of_mem_tail hm)).1 (mem_yf.mp hb)
    · simp only [List.length_tail] at hi
      rw [List.getElem_tail, hpget _ (by omega), hA (i + 1) (by omega) (by omega)]; omega
    · simp only [List.length_tail] at hi ⊢
      rw [List.getElem_tail, hpget _ (by omega), hB (i + 1) (by omega) (by omega)]
end C11b
end TB29
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (h4 : 5 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1)
    (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = p1 ∨ v = pn) :
    (∃ x ∈ X, ∀ v ∈ P.tail, ¬ G.Adj x v) ∨
      (∃ x1 ∈ X, ∃ x2 ∈ X, ¬ G.Adj x1 x2 ∧ IsInducedPath G (x1 :: (P.tail ++ [x2]))) := by
  exact TB29.l211 G hG X Y hXY hXn hYn hX hY hXYc P hP hPX heven h4 p1 pn h1 hn hXc hYc
