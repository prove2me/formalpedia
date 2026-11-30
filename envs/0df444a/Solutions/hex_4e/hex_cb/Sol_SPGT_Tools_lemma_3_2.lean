-- Prove2me | solution 1 for SPGT.Tools.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:54:29.733895+00:00
-- url     : https://prove2.me/submissions/e41bb0d6-ce34-47a8-a21e-819f59c55e19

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
section L32
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem ip_trunc {H : SimpleGraph V} {r : ℕ → V} {L l : ℕ} (hr : IP H r L) (hl : l ≤ L) :
    IP H r l :=
  ⟨fun i j hi hj he => hr.inj i j (by omega) (by omega) he,
    fun i j hi hj => hr.adj i j (by omega) (by omega)⟩
theorem ip_wr {H : SimpleGraph V} {r : ℕ → V} {l : ℕ} (hr : IP H r l) {a b : V} (hab : a ≠ b)
    (hnab : ¬ H.Adj a b) (har : ∀ i, i ≤ l → a ≠ r i) (hbr : ∀ i, i ≤ l → b ≠ r i)
    (ha : ∀ i, i ≤ l → (H.Adj a (r i) ↔ i = 0)) (hb : ∀ i, i ≤ l → (H.Adj b (r i) ↔ i = l)) :
    ∃ w : ℕ → V, IP H w (l + 2) ∧ w 0 = a ∧ w (l + 2) = b ∧ ∀ t, t ≤ l → w (t + 1) = r t := by
  have h1 : IP H (app (fun _ => a) 0 r) (0 + l + 1) := (IP.single H a).append hr
    (fun i j hi hj => har j hj) (fun i j hi hj => by
      show H.Adj a (r j) ↔ _
      rw [ha j hj]; constructor <;> intro h <;> omega)
  have hv1 : ∀ i, i ≤ 0 + l + 1 → (i = 0 ∧ app (fun _ => a) 0 r i = a) ∨
      (0 < i ∧ app (fun _ => a) 0 r i = r (i - 1)) := by
    intro i hi
    by_cases h0 : i = 0
    · left; subst h0; exact ⟨rfl, by rw [app_le le_rfl]⟩
    · right; refine ⟨by omega, ?_⟩; rw [app_gt (by omega)]; congr 1
  have h2 := h1.append (IP.single H b) (fun i j hi hj => by
      rcases hv1 i hi with ⟨-, e⟩ | ⟨-, e⟩
      · rw [e]; exact hab
      · rw [e]; exact fun he => hbr _ (by omega) he.symm)
    (fun i j hi hj => by
      rcases hv1 i hi with ⟨h0, e⟩ | ⟨h0, e⟩
      · rw [e]; show H.Adj a b ↔ _
        simp only [hnab, false_iff]; omega
      · rw [e]; show H.Adj (r (i - 1)) b ↔ _
        rw [H.adj_comm, hb _ (by omega)]; constructor <;> intro h <;> omega)
  refine ⟨_, by rwa [show 0 + l + 1 + 0 + 1 = l + 2 by omega] at h2, ?_, ?_, fun t ht => ?_⟩
  · rw [app_le (by omega), app_le le_rfl]
  · rw [app_gt (by omega)]
  · rw [app_le (by omega), app_gt (by omega)]; congr 1
theorem seg_mem {p : ℕ → V} {i0 i1 : ℕ} {v : V} :
    v ∈ (Finset.Icc i0 i1).image p ↔ ∃ t, i0 ≤ t ∧ t ≤ i1 ∧ p t = v := by
  simp only [Finset.mem_image, Finset.mem_Icc, and_assoc]
theorem ac_seg {G : SimpleGraph V} {p : ℕ → V} {M : ℕ} (hp : IP G p M) {i0 i1 : ℕ}
    (h01 : i0 ≤ i1) (h1M : i1 ≤ M) : AC Gᶜ ((Finset.Icc i0 i1).image p) := by
  have hmem : ∀ t, i0 ≤ t → t ≤ i1 → p t ∈ (Finset.Icc i0 i1).image p :=
    fun t h1 h2 => seg_mem.mpr ⟨t, h1, h2, rfl⟩
  have hreach : ∀ t, i0 ≤ t → t ≤ i1 →
      (Hgraph G ((Finset.Icc i0 i1).image p)).Reachable (p i0) (p t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact SimpleGraph.Reachable.refl _
    | succ t ht ih =>
      intro ht1
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨(hp.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl), hmem t ht (by omega),
        hmem (t + 1) (by omega) ht1⟩
  refine ⟨⟨p i0, hmem i0 le_rfl h01⟩, fun a ha b hb => ?_⟩
  rw [compl_compl]
  obtain ⟨ta, ha1, ha2, rfl⟩ := seg_mem.mp ha
  obtain ⟨tb, hb1, hb2, rfl⟩ := seg_mem.mp hb
  exact (hreach ta ha1 ha2).symm.trans (hreach tb hb1 hb2)
theorem xc_seg {G : SimpleGraph V} {p : ℕ → V} {M : ℕ} (hp : IP G p M) {t i0 i1 : ℕ}
    (ht : t ≤ M) (h1M : i1 ≤ M) (hfar : t + 2 ≤ i0 ∨ i1 + 2 ≤ t) :
    XC Gᶜ ((Finset.Icc i0 i1).image p) (p t) := by
  refine ⟨fun hv => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs1, hs2, he⟩ := seg_mem.mp hv
    have := hp.inj s t (by omega) ht he; omega
  · obtain ⟨s, hs1, hs2, rfl⟩ := seg_mem.mp hx
    rw [SimpleGraph.compl_adj]
    refine ⟨fun he => ?_, fun hh => ?_⟩
    · have := hp.inj t s ht (by omega) he; omega
    · have := (hp.adj t s ht (by omega)).mp hh; omega
theorem not_xc_of {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ S) (hadj : G.Adj v x) :
    ¬ XC Gᶜ S v := fun h => ((SimpleGraph.compl_adj _ _ _).mp (h.2 x hx)).2 hadj
theorem core32 {G : SimpleGraph V} (hG : IsBerge G) {p : ℕ → V} {M : ℕ} (hp : IP G p M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k + 2 ≤ M) {r : ℕ → V} {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hr : IP Gᶜ r (n + 1)) (hr0 : r 0 = p k) (hrn : r (n + 1) = p (k + 1))
    (hnb1 : ∀ j, 1 ≤ j → j ≤ n → ∃ t, t < k ∧ G.Adj (r j) (p t))
    (hnb2 : ∀ j, 1 ≤ j → j ≤ n → ∃ t, k + 2 ≤ t ∧ t ≤ M ∧ G.Adj (r j) (p t)) :
    (2 ≤ k ∧ ∀ t j, k ≤ t + 2 → t ≤ k + 2 → 1 ≤ j → j ≤ n →
        (¬ G.Adj (p t) (r j) ↔ (t + 1 = k ∧ j = n) ∨ (t = k ∧ j = 1) ∨ (t = k + 1 ∧ j = n))) ∨
      (k + 3 ≤ M ∧ ∀ t j, k ≤ t + 1 → t ≤ k + 3 → 1 ≤ j → j ≤ n →
        (¬ G.Adj (p t) (r j) ↔ (t = k ∧ j = 1) ∨ (t = k + 1 ∧ j = n) ∨ (t = k + 2 ∧ j = 1))) := by
  classical
  have hGc : IsBerge Gᶜ := ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
  have padj := hp.adj
  have pinj := hp.inj
  have radj := hr.adj
  have qnot : ∀ j, 1 ≤ j → j ≤ n → ∀ t, t ≤ M → r j ≠ p t := by
    intro j hj1 hjn t ht he
    obtain ⟨t1, ht1, h1⟩ := hnb1 j hj1 hjn
    obtain ⟨t2, ht2, ht2M, h2⟩ := hnb2 j hj1 hjn
    rw [he] at h1 h2
    have := (padj t t1 ht (by omega)).mp h1
    have := (padj t t2 ht ht2M).mp h2
    omega
  have rnot : ∀ i, i ≤ n + 1 → ∀ t, t ≤ M → r i = p t →
      (i = 0 ∧ t = k) ∨ (i = n + 1 ∧ t = k + 1) := by
    intro i hi t ht he
    by_cases hi0 : i = 0
    · subst hi0; rw [hr0] at he; left; exact ⟨rfl, (pinj k t (by omega) ht he).symm⟩
    by_cases hin : i = n + 1
    · subst hin; rw [hrn] at he; right; exact ⟨rfl, (pinj (k + 1) t (by omega) ht he).symm⟩
    exact absurd he (qnot i (by omega) (by omega) t ht)
  have pc : ∀ i j, i ≤ M → j ≤ M → (Gᶜ.Adj (p i) (p j) ↔ i ≠ j ∧ ¬ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi hj
    rw [SimpleGraph.compl_adj, padj i j hi hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun he => h1 (by rw [he]), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun he => h1 (pinj i j hi hj he), h2⟩
  have key : ∀ t j, 1 ≤ j → j ≤ n → t ≤ M → (¬ G.Adj (p t) (r j) ↔ Gᶜ.Adj (p t) (r j)) := by
    intro t j hj1 hjn ht
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => ⟨fun he => qnot j hj1 hjn t ht he.symm, h⟩, fun h => h.2⟩
  have hodd2 : Odd (n + 2) := by obtain ⟨c, hc⟩ := hn; exact ⟨c + 1, by omega⟩
  set A := (Finset.Icc 0 (k - 1)).image p with hAdef
  set B := (Finset.Icc (k + 2) M).image p with hBdef
  set Pr : ℕ → V := fun t => r (n + 1 - t) with hPr
  have hS : Setup Gᶜ A B Pr (n + 1) := by
    refine ⟨hGc, ac_seg hp (by omega) (by omega), ac_seg hp (by omega) le_rfl, ?_, ?_, hr.rev,
      by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hv'
      obtain ⟨t1, -, h1, rfl⟩ := seg_mem.mp hv
      obtain ⟨t2, h2, h2M, he⟩ := seg_mem.mp hv'
      have := pinj _ _ h2M (by omega) he; omega
    · intro x hx y hy
      obtain ⟨t1, -, h1, rfl⟩ := seg_mem.mp hx
      obtain ⟨t2, h2, h2M, rfl⟩ := seg_mem.mp hy
      rw [pc _ _ (by omega) h2M]; omega
    · obtain ⟨c, hc⟩ := hn; exact ⟨c + 1, by omega⟩
    · intro t ht hv
      obtain ⟨t1, -, h1, he⟩ := seg_mem.mp hv
      rcases rnot _ (by omega) t1 (by omega) he.symm with h | h <;> omega
    · intro t ht hv
      obtain ⟨t1, h1, h1M, he⟩ := seg_mem.mp hv
      rcases rnot _ (by omega) t1 h1M he.symm with h | h <;> omega
    · show XC Gᶜ A (r (n + 1 - 0))
      rw [Nat.sub_zero, hrn]; exact xc_seg hp (by omega) (by omega) (Or.inr (by omega))
    · intro t ht0 htn
      show ¬ XC Gᶜ A (r (n + 1 - t))
      by_cases hi0 : n + 1 - t = 0
      · rw [hi0, hr0]
        exact not_xc_of (seg_mem.mpr ⟨k - 1, by omega, le_rfl, rfl⟩)
          ((padj k (k - 1) (by omega) (by omega)).mpr (Or.inr (by omega)))
      · obtain ⟨t1, ht1, h1⟩ := hnb1 (n + 1 - t) (by omega) (by omega)
        exact not_xc_of (seg_mem.mpr ⟨t1, by omega, by omega, rfl⟩) h1
    · show XC Gᶜ B (r (n + 1 - (n + 1)))
      rw [Nat.sub_self, hr0]; exact xc_seg hp (by omega) le_rfl (Or.inl (by omega))
    · intro t htn
      show ¬ XC Gᶜ B (r (n + 1 - t))
      by_cases hi : n + 1 - t = n + 1
      · rw [hi, hrn]
        exact not_xc_of (seg_mem.mpr ⟨k + 2, le_rfl, hkM, rfl⟩)
          ((padj (k + 1) (k + 2) (by omega) (by omega)).mpr (Or.inl rfl))
      · obtain ⟨t2, ht2, ht2M, h2⟩ := hnb2 (n + 1 - t) (by omega) (by omega)
        exact not_xc_of (seg_mem.mpr ⟨t2, ht2, ht2M, rfl⟩) h2
  rcases hS.core with ⟨a, ha, b, hb, hnab, hA', hB'⟩ | ⟨a, ha, b, hb, hnab, hA', hB'⟩
  · left
    have hAr : ∀ i, i ≤ n → (Gᶜ.Adj a (r i) ↔ i = n) := by
      intro i hi
      have := hA' (n + 1 - i) (by omega) (by omega)
      simp only [hPr, show n + 1 - (n + 1 - i) = i by omega] at this
      rw [this]; constructor <;> intro h <;> omega
    have hBr : ∀ i, i ≤ n → (Gᶜ.Adj b (r i) ↔ i = 0) := by
      intro i hi
      have := hB' (n + 1 - i) (by omega) (by omega)
      simp only [hPr, show n + 1 - (n + 1 - i) = i by omega] at this
      rw [this]; constructor <;> intro h <;> omega
    obtain ⟨ia, -, hia, rfl⟩ := seg_mem.mp ha
    obtain ⟨ib, -, hib, rfl⟩ := seg_mem.mp hb
    have hia' : ia + 1 = k := by
      have h1 := (hAr 0 (by omega)).not.mpr (by omega)
      rw [hr0, pc _ _ (by omega) (by omega)] at h1
      omega
    have hab : ia ≠ ib := by
      intro he; subst he
      have h1 := (hAr n le_rfl).mpr rfl
      have h2 := (hBr n le_rfl).mp h1; omega
    have hib' : ib + 2 = k := by
      rw [pc _ _ (by omega) (by omega)] at hnab
      omega
    obtain ⟨w, hw, hw0, hwl, hwm⟩ := ip_wr (ip_trunc hr (by omega) : IP Gᶜ r n)
      (a := p ib) (b := p ia)
      (fun he => hab (pinj _ _ (by omega) (by omega) he).symm)
      (by rw [pc _ _ (by omega) (by omega)]; omega)
      (fun i hi he => by rcases rnot i (by omega) ib (by omega) he.symm with h | h <;> omega)
      (fun i hi he => by rcases rnot i (by omega) ia (by omega) he.symm with h | h <;> omega)
      hBr hAr
    have hwi : ∀ i, 1 ≤ i → i ≤ n + 1 → w i = r (i - 1) := fun i h1 h2 => by
      have := hwm (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
    have hwX : ∀ i, i ≤ n + 2 → w i ∉ (Finset.Icc (k + 1) M).image p := by
      intro i hi hv
      obtain ⟨t, ht1, htM, he⟩ := seg_mem.mp hv
      by_cases hi0 : i = 0
      · subst hi0; rw [hw0] at he; have := pinj _ _ htM (by omega) he; omega
      by_cases hil : i = n + 2
      · subst hil; rw [hwl] at he; have := pinj _ _ htM (by omega) he; omega
      rw [hwi i (by omega) (by omega)] at he
      rcases rnot (i - 1) (by omega) t htM he.symm with h | h <;> omega
    have hnotxc : ∀ i, 1 ≤ i → i ≤ n + 1 → ¬ XC Gᶜ ((Finset.Icc (k + 1) M).image p) (w i) := by
      intro i hi1 hi
      rw [hwi i hi1 hi]
      by_cases hi0 : i - 1 = 0
      · rw [hi0, hr0]
        exact not_xc_of (seg_mem.mpr ⟨k + 1, le_rfl, by omega, rfl⟩)
          ((padj k (k + 1) (by omega) (by omega)).mpr (Or.inl rfl))
      · obtain ⟨t, ht, htM, hadj⟩ := hnb2 (i - 1) (by omega) (by omega)
        exact not_xc_of (seg_mem.mpr ⟨t, by omega, htM, rfl⟩) hadj
    have hxc0 : XC Gᶜ ((Finset.Icc (k + 1) M).image p) (w 0) := by
      rw [hw0]; exact xc_seg hp (by omega) le_rfl (Or.inl (by omega))
    have hxcl : XC Gᶜ ((Finset.Icc (k + 1) M).image p) (w (n + 2)) := by
      rw [hwl]; exact xc_seg hp (by omega) le_rfl (Or.inl (by omega))
    rcases wonderful hGc (ac_seg hp (by omega) le_rfl) (n + 2) w hw hodd2 hwX hxc0 hxcl with
      ⟨i, hi, h1, h2⟩ | ⟨h5, x1, x2, hx1, hx2, hx12, hnx, hL1, hL2⟩ | ⟨h3, -⟩
    · exfalso
      by_cases hi0 : i = 0
      · subst hi0; exact hnotxc 1 le_rfl (by omega) h2
      · exact hnotxc i (by omega) (by omega) h1
    · refine ⟨by omega, fun t j ht1 ht2 hj1 hjn => ?_⟩
      obtain ⟨i2, hi2a, hi2M, rfl⟩ := seg_mem.mp hx2
      obtain ⟨i1, hi1a, hi1M, rfl⟩ := seg_mem.mp hx1
      have hw1 : w 1 = r 0 := hwm 0 (by omega)
      have e2 : i2 = k + 1 := by
        have h := (hL2 1 (by omega)).not.mpr (by omega)
        rw [hw1, hr0, pc _ _ hi2M (by omega)] at h
        omega
      have hi12 : i1 ≠ i2 := fun he => hx12 (by rw [he])
      have e1 : i1 = k + 2 := by
        rw [pc _ _ hi1M hi2M] at hnx
        omega
      rw [key t j hj1 hjn (by omega)]
      rcases (show t = k - 2 ∨ t = k - 1 ∨ t = k ∨ t = k + 1 ∨ t = k + 2 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · rw [show k - 2 = ib by omega, hBr j (by omega)]; constructor <;> intro h <;> omega
      · rw [show k - 1 = ia by omega, hAr j (by omega)]; constructor <;> intro h <;> omega
      · rw [← hr0, radj 0 j (by omega) (by omega)]; constructor <;> intro h <;> omega
      · rw [← hrn, radj (n + 1) j le_rfl (by omega)]; constructor <;> intro h <;> omega
      · have hwj : w (j + 1) = r j := hwm j (by omega)
        rw [show k + 2 = i1 by omega, ← hwj, hL1 (j + 1) (by omega)]
        constructor <;> intro h <;> omega
    · omega
  · right
    have hAr : ∀ i, 1 ≤ i → i ≤ n + 1 → (Gᶜ.Adj a (r i) ↔ i = n + 1) := by
      intro i hi1 hi
      have := hA' (n + 1 - i) (by omega)
      simp only [hPr, show n + 1 - (n + 1 - i) = i by omega] at this
      rw [this]; constructor <;> intro h <;> omega
    have hBr : ∀ i, 1 ≤ i → i ≤ n + 1 → (Gᶜ.Adj b (r i) ↔ i = 1) := by
      intro i hi1 hi
      have := hB' (n + 1 - i) (by omega)
      simp only [hPr, show n + 1 - (n + 1 - i) = i by omega] at this
      rw [this]; constructor <;> intro h <;> omega
    obtain ⟨ia, hia1, hia, rfl⟩ := seg_mem.mp ha
    obtain ⟨ib, hib1, hib, rfl⟩ := seg_mem.mp hb
    have hib' : ib = k + 2 := by
      have h1 := (hBr (n + 1) (by omega) le_rfl).not.mpr (by omega)
      rw [hrn, pc _ _ (by omega) (by omega)] at h1
      omega
    have hab : ia ≠ ib := by
      intro he; subst he
      have h1 := (hAr (n + 1) (by omega) le_rfl).mpr rfl
      have h2 := (hBr (n + 1) (by omega) le_rfl).mp h1; omega
    have hia' : ia = k + 3 := by
      rw [pc _ _ (by omega) (by omega)] at hnab
      omega
    have hr' : IP Gᶜ (fun t => r (1 + t)) n := by
      have := hr.sub 1 (n + 1) (by omega) le_rfl
      rwa [show n + 1 - 1 = n by omega] at this
    obtain ⟨w, hw, hw0, hwl, hwm⟩ := ip_wr hr' (a := p ib) (b := p ia)
      (fun he => hab (pinj _ _ (by omega) (by omega) he).symm)
      (by rw [pc _ _ (by omega) (by omega)]; omega)
      (fun i hi he => by rcases rnot (1 + i) (by omega) ib (by omega) he.symm with h | h <;> omega)
      (fun i hi he => by rcases rnot (1 + i) (by omega) ia (by omega) he.symm with h | h <;> omega)
      (fun i hi => by
        show Gᶜ.Adj (p ib) (r (1 + i)) ↔ i = 0
        rw [hBr (1 + i) (by omega) (by omega)]; constructor <;> intro h <;> omega)
      (fun i hi => by
        show Gᶜ.Adj (p ia) (r (1 + i)) ↔ i = n
        rw [hAr (1 + i) (by omega) (by omega)]; constructor <;> intro h <;> omega)
    have hwi : ∀ i, 1 ≤ i → i ≤ n + 1 → w i = r i := fun i h1 h2 => by
      have := hwm (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega, show 1 + (i - 1) = i by omega] at this
    have hwX : ∀ i, i ≤ n + 2 → w i ∉ (Finset.Icc 0 k).image p := by
      intro i hi hv
      obtain ⟨t, ht1, htM, he⟩ := seg_mem.mp hv
      by_cases hi0 : i = 0
      · subst hi0; rw [hw0] at he; have := pinj _ _ (by omega) (by omega) he; omega
      by_cases hil : i = n + 2
      · subst hil; rw [hwl] at he; have := pinj _ _ (by omega) (by omega) he; omega
      rw [hwi i (by omega) (by omega)] at he
      rcases rnot i (by omega) t (by omega) he.symm with h | h <;> omega
    have hnotxc : ∀ i, 1 ≤ i → i ≤ n + 1 → ¬ XC Gᶜ ((Finset.Icc 0 k).image p) (w i) := by
      intro i hi1 hi
      rw [hwi i hi1 hi]
      by_cases hin : i = n + 1
      · rw [hin, hrn]
        exact not_xc_of (seg_mem.mpr ⟨k, by omega, le_rfl, rfl⟩)
          ((padj (k + 1) k (by omega) (by omega)).mpr (Or.inr rfl))
      · obtain ⟨t, ht, hadj⟩ := hnb1 i (by omega) (by omega)
        exact not_xc_of (seg_mem.mpr ⟨t, by omega, by omega, rfl⟩) hadj
    have hxc0 : XC Gᶜ ((Finset.Icc 0 k).image p) (w 0) := by
      rw [hw0]; exact xc_seg hp (by omega) (by omega) (Or.inr (by omega))
    have hxcl : XC Gᶜ ((Finset.Icc 0 k).image p) (w (n + 2)) := by
      rw [hwl]; exact xc_seg hp (by omega) (by omega) (Or.inr (by omega))
    rcases wonderful hGc (ac_seg hp (by omega) (by omega)) (n + 2) w hw hodd2 hwX hxc0 hxcl with
      ⟨i, hi, h1, h2⟩ | ⟨h5, x1, x2, hx1, hx2, hx12, hnx, hL1, hL2⟩ | ⟨h3, -⟩
    · exfalso
      by_cases hi0 : i = 0
      · subst hi0; exact hnotxc 1 le_rfl (by omega) h2
      · exact hnotxc i (by omega) (by omega) h1
    · refine ⟨by omega, fun t j ht1 ht2 hj1 hjn => ?_⟩
      obtain ⟨i2, hi2a, hi2M, rfl⟩ := seg_mem.mp hx2
      obtain ⟨i1, hi1a, hi1M, rfl⟩ := seg_mem.mp hx1
      have e1 : i1 = k := by
        have h := (hL1 (n + 1) (by omega)).not.mpr (by omega)
        rw [hwi (n + 1) (by omega) le_rfl, hrn, pc _ _ (by omega) (by omega)] at h
        omega
      have hi12 : i1 ≠ i2 := fun he => hx12 (by rw [he])
      have e2 : i2 + 1 = k := by
        rw [pc _ _ (by omega) (by omega)] at hnx
        omega
      rw [key t j hj1 hjn (by omega)]
      rcases (show t = k - 1 ∨ t = k ∨ t = k + 1 ∨ t = k + 2 ∨ t = k + 3 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · rw [show k - 1 = i2 by omega, ← hwi j hj1 (by omega), hL2 j (by omega)]
        constructor <;> intro h <;> omega
      · rw [← hr0, radj 0 j (by omega) (by omega)]; constructor <;> intro h <;> omega
      · rw [← hrn, radj (n + 1) j le_rfl (by omega)]; constructor <;> intro h <;> omega
      · rw [show k + 2 = ib by omega, hBr j hj1 (by omega)]; constructor <;> intro h <;> omega
      · rw [show k + 3 = ia by omega, hAr j hj1 (by omega)]; constructor <;> intro h <;> omega
    · omega
end L32
section L32b
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem l32 (G : SimpleGraph V) (hG : IsBerge G) (P Q : List V) (hP : IsInducedPath G P)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ P.length) (ps ps1 : V) (hps : P[k]? = some ps)
    (hps1 : P[k + 1]? = some ps1) (hQ : IsInducedPath Gᶜ (ps :: (Q ++ [ps1])))
    (hn : Odd Q.length) (hn2 : 2 ≤ Q.length)
    (hnb1 : ∀ q ∈ Q, ∃ t p, t < k ∧ P[t]? = some p ∧ G.Adj q p)
    (hnb2 : ∀ q ∈ Q, ∃ t p, k + 2 ≤ t ∧ P[t]? = some p ∧ G.Adj q p) :
    (2 ≤ k ∧ ∀ t p j q, k ≤ t + 2 → t ≤ k + 2 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t + 1 = k ∧ j + 1 = Q.length) ∨ (t = k ∧ j = 0) ∨
          (t = k + 1 ∧ j + 1 = Q.length))) ∨
      (k + 4 ≤ P.length ∧ ∀ t p j q, k ≤ t + 1 → t ≤ k + 3 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t = k ∧ j = 0) ∨ (t = k + 1 ∧ j + 1 = Q.length) ∨
          (t = k + 2 ∧ j = 0))) := by
  classical
  have hp : IP G (fun t => P.getD t ps) (P.length - 1) := IP_of_isInducedPath hP ps
  have hr0' := IP_of_isInducedPath hQ ps
  have hRl : (ps :: (Q ++ [ps1])).length - 1 = Q.length + 1 := by simp
  rw [hRl] at hr0'
  have hn3 : 3 ≤ Q.length := by obtain ⟨c, hc⟩ := hn; omega
  have hpk : P.getD k ps = ps := getD_of_getElem? hps
  have hpk1 : P.getD (k + 1) ps = ps1 := getD_of_getElem? hps1
  have hr0 : (ps :: (Q ++ [ps1])).getD 0 ps = P.getD k ps := by rw [hpk]; rfl
  have hrq : ∀ j (hj : j < Q.length), (ps :: (Q ++ [ps1])).getD (j + 1) ps = Q[j] := by
    intro j hj
    rw [getD_eq_getElem' ps (by simp; omega)]
    simp [List.getElem_append_left hj]
  have hrn : (ps :: (Q ++ [ps1])).getD (Q.length + 1) ps = P.getD (k + 1) ps := by
    rw [hpk1, getD_eq_getElem' ps (by simp)]
    simp
  have hnb1' : ∀ j, 1 ≤ j → j ≤ Q.length → ∃ t, t < k ∧
      G.Adj ((ps :: (Q ++ [ps1])).getD j ps) (P.getD t ps) := by
    intro j hj1 hjn
    obtain ⟨t, p', ht, hp', hadj⟩ := hnb1 _ (List.getElem_mem (show j - 1 < Q.length by omega))
    refine ⟨t, ht, ?_⟩
    have e := hrq (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at e
    rw [e, getD_of_getElem? hp']; exact hadj
  have hnb2' : ∀ j, 1 ≤ j → j ≤ Q.length → ∃ t, k + 2 ≤ t ∧ t ≤ P.length - 1 ∧
      G.Adj ((ps :: (Q ++ [ps1])).getD j ps) (P.getD t ps) := by
    intro j hj1 hjn
    obtain ⟨t, p', ht, hp', hadj⟩ := hnb2 _ (List.getElem_mem (show j - 1 < Q.length by omega))
    obtain ⟨htl, -⟩ := List.getElem?_eq_some_iff.mp hp'
    refine ⟨t, ht, by omega, ?_⟩
    have e := hrq (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at e
    rw [e, getD_of_getElem? hp']; exact hadj
  rcases core32 hG hp hk1 (by omega) hn hn3 hr0' hr0 hrn hnb1' hnb2' with ⟨hk, hc⟩ | ⟨hk, hc⟩
  · left
    refine ⟨hk, fun t p' j q' ht1 ht2 hpt hqj => ?_⟩
    obtain ⟨hjl, hqe⟩ := List.getElem?_eq_some_iff.mp hqj
    rw [← getD_of_getElem? (d := ps) hpt, ← hqe, ← hrq j hjl,
      hc t (j + 1) ht1 ht2 (by omega) (by omega)]
    constructor <;> intro h <;> omega
  · right
    refine ⟨by omega, fun t p' j q' ht1 ht2 hpt hqj => ?_⟩
    obtain ⟨hjl, hqe⟩ := List.getElem?_eq_some_iff.mp hqj
    rw [← getD_of_getElem? (d := ps) hpt, ← hqe, ← hrq j hjl,
      hc t (j + 1) ht1 ht2 (by omega) (by omega)]
    constructor <;> intro h <;> omega
end L32b
end TB29
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (P Q : List V) (hP : IsInducedPath G P)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ P.length) (ps ps1 : V) (hps : P[k]? = some ps)
    (hps1 : P[k + 1]? = some ps1) (hQ : IsInducedPath Gᶜ (ps :: (Q ++ [ps1])))
    (hn : Odd Q.length) (hn2 : 2 ≤ Q.length)
    (hnb1 : ∀ q ∈ Q, ∃ t p, t < k ∧ P[t]? = some p ∧ G.Adj q p)
    (hnb2 : ∀ q ∈ Q, ∃ t p, k + 2 ≤ t ∧ P[t]? = some p ∧ G.Adj q p) :
    (2 ≤ k ∧ ∀ t p j q, k ≤ t + 2 → t ≤ k + 2 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t + 1 = k ∧ j + 1 = Q.length) ∨ (t = k ∧ j = 0) ∨
          (t = k + 1 ∧ j + 1 = Q.length))) ∨
      (k + 4 ≤ P.length ∧ ∀ t p j q, k ≤ t + 1 → t ≤ k + 3 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t = k ∧ j = 0) ∨ (t = k + 1 ∧ j + 1 = Q.length) ∨
          (t = k + 2 ∧ j = 0))) := by
  exact TB29.l32 G hG P Q hP k hk1 hk2 ps ps1 hps hps1 hQ hn hn2 hnb1 hnb2
