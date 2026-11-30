-- Prove2me | solution 1 for StrongPerfectGraph.OddPrism.no_anticonnected_breaking_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:11.386729+00:00
-- url     : https://prove2.me/submissions/bdd68eb5-6808-481b-ac72-7c85e90c0987

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_47.hex_d0.Def_StrongPerfectGraph_OddPrism_IsStepConnectedStrip
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_aa.hex_95.Thm_SPGT_S10_lemma_10_4
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
import Theorems.hex_03.hex_f2.Thm_SPGT_Tools_lemma_3_3
import Theorems.hex_43.hex_e3.Thm_SPGT_S13_lemma_11_1
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
import Theorems.hex_06.hex_18.Thm_SPGT_Tools_lemma_2_6
import Theorems.hex_1a.hex_fb.Thm_SPGT_Tools_lemma_2_7_1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
theorem infix_of_get {α : Type*} {l : List α} {t : ℕ} {x y : α} (hx : l[t]? = some x)
    (hy : l[t + 1]? = some y) : [x, y] <:+: l := by
  have h : (l.drop t).take 2 = [x, y] := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_take, List.getElem?_drop]
    rcases n with _ | _ | n
    · simpa using hx
    · simpa [Nat.add_comm] using hy
    · simp
  rw [← h]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
def trk {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) (u v : Fin 4) : List (Fin n) :=
  if u < v then R u v else if v < u then (R v u).reverse else []
theorem trk_of_lt {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : u < v) :
    trk R u v = R u v := by simp [trk, h]
theorem trk_of_gt {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : v < u) :
    trk R u v = (R v u).reverse := by simp [trk, h, not_lt.2 h.le]
theorem mem_trk {n : ℕ} (R : Fin 4 → Fin 4 → List (Fin n)) {u v : Fin 4} (h : u ≠ v) (x : Fin n) :
    x ∈ trk R u v ↔ x ∈ R (min u v) (max u v) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [trk_of_lt R h, min_eq_left h.le, max_eq_right h.le]
  · rw [trk_of_gt R h, min_eq_right h.le, max_eq_left h.le, List.mem_reverse]
theorem subdiv_of_K4 {n : ℕ} (H : SimpleGraph (Fin n)) (br : Fin 4 → Fin n)
    (R : Fin 4 → Fin 4 → List (Fin n)) (h : SPGT.IsK4Subdivision H br R) :
    OddPrism.IsSubdivision OddPrism.K4 H := by
  obtain ⟨hinj, hR, hcov, hbr, hdisj, hadj⟩ := h
  have chain : ∀ i j, i < j → (R i j).IsChain H.Adj := by
    intro i j hij
    rw [List.isChain_iff_getElem]
    intro t ht
    exact (hadj _ _).2 ⟨i, j, hij, t, ht, Or.inl ⟨by simp, by simp⟩⟩
  refine ⟨⟨br, hinj⟩, trk R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have huv : u ≠ v := huv
    rcases lt_or_gt_of_ne huv with h | h
    · rw [trk_of_gt R h, trk_of_lt R h]
    · rw [trk_of_gt R h, trk_of_lt R h, List.reverse_reverse]
  · intro u v huv
    have huv : u ≠ v := huv
    rcases lt_or_gt_of_ne huv with h | h
    · rw [trk_of_lt R h]
      obtain ⟨_, hnd, h1, h2⟩ := hR u v h
      exact ⟨h1, h2, hnd, chain u v h⟩
    · rw [trk_of_gt R h]
      obtain ⟨_, hnd, h1, h2⟩ := hR v u h
      refine ⟨by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1,
        List.nodup_reverse.2 hnd, ?_⟩
      rw [List.isChain_reverse]
      exact (chain v u h).imp (fun a b hab => hab.symm)
  · intro u v huv x hx hxu hxv
    have huv : u ≠ v := huv
    rw [mem_trk R huv] at hx
    rintro ⟨k, rfl⟩
    have hlt : min u v < max u v := by
      rcases lt_or_gt_of_ne huv with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    rcases hbr _ _ hlt k hx with hk | hk
    · rcases min_choice u v with hm | hm <;> rw [hm] at hk <;> subst hk
      · exact hxu rfl
      · exact hxv rfl
    · rcases max_choice u v with hm | hm <;> rw [hm] at hk <;> subst hk
      · exact hxu rfl
      · exact hxv rfl
  · intro u v u' v' huv hu'v' hne x hx hx'
    have huv : u ≠ v := huv
    have hu'v' : u' ≠ v' := hu'v'
    rw [mem_trk R huv] at hx
    rw [mem_trk R hu'v'] at hx'
    have hlt : ∀ a b : Fin 4, a ≠ b → min a b < max a b := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hne' : (min u v, max u v) ≠ (min u' v', max u' v') := by
      intro heq
      apply hne
      simp only [Prod.mk.injEq] at heq
      rcases le_total u v with h1 | h1 <;> rcases le_total u' v' with h2 | h2 <;>
        simp_all [min_eq_left, min_eq_right, max_eq_left, max_eq_right, Sym2.eq_swap]
    obtain ⟨m, hm⟩ := hdisj _ _ _ _ (hlt u v huv) (hlt u' v' hu'v') hne' x hx hx'
    exact ⟨m, hm.symm⟩
  · intro x
    obtain ⟨i, j, hij, hx⟩ := hcov x
    refine Or.inr ⟨i, j, hij.ne, ?_⟩
    rw [trk_of_lt R hij]; exact hx
  · intro x y hxy
    obtain ⟨i, j, hij, t, ht, hc⟩ := (hadj x y).1 hxy
    rcases hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨i, j, hij.ne, by rw [trk_of_lt R hij]; exact infix_of_get hx hy⟩
    · refine ⟨j, i, hij.ne', ?_⟩
      rw [trk_of_gt R hij]
      have hl : t + 1 < (R i j).length := ht
      apply infix_of_get (t := (R i j).length - 1 - (t + 1))
      · rw [List.getElem?_reverse (by omega)]
        convert hx using 2; omega
      · rw [List.getElem?_reverse (by omega)]
        convert hy using 2; omega
theorem appearsIn_of_appearsK4 {V : Type*} (G : SimpleGraph V) (h : SPGT.AppearsK4 G) :
    OddPrism.AppearsIn OddPrism.K4 G := by
  obtain ⟨n, H, br, R, hs, hb, he⟩ := h
  exact ⟨n, H, subdiv_of_K4 H br R hs, hb, he⟩
theorem not_nd_of_not_appearsIn {V : Type*} (G : SimpleGraph V) (h : ¬ OddPrism.AppearsIn OddPrism.K4 G) :
    ¬ SPGT.AppearsK4Nondegenerate G := by
  rintro ⟨n, H, br, R, hs, hb, _, he⟩
  exact h (appearsIn_of_appearsK4 G ⟨n, H, br, R, hs, hb, he⟩)
section basics
variable {V : Type*}
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem mem_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : y ∈ l :=
  List.mem_of_getElem? h
theorem nd_idx {l : List V} (hnd : l.Nodup) {a b : ℕ} {y : V} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b :=
  (List.getElem?_inj (lt_of_get ha) hnd).1 (ha.trans hb.symm)
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
theorem ip_of {G : SimpleGraph V} {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    (h : ∀ a b y z, p[a]? = some y → p[b]? = some z → (G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a))) :
    Main.IsInducedPath G p := by
  refine ⟨hne, hnd, fun x y => ?_⟩
  simp only [List.get_eq_getElem]
  exact h x y _ _ (List.getElem?_eq_getElem x.2) (List.getElem?_eq_getElem y.2)
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ} (hn : 1 ≤ n) :
    Main.IsInducedPath G (p.take n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.take_sublist _ _)) ?_
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact hp.1 h
  · intro a b y z ha hb
    rw [List.getElem?_take] at ha hb
    split_ifs at ha hb
    exact ip_adj hp ha hb
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ}
    (hn : n < p.length) : Main.IsInducedPath G (p.drop n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.drop_sublist _ _)) ?_
  · intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  · intro a b y z ha hb
    rw [List.getElem?_drop] at ha hb
    rw [ip_adj hp ha hb]
    omega
theorem ip_rev {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) :
    Main.IsInducedPath G p.reverse := by
  refine ip_of (by simpa using hp.1) (List.nodup_reverse.2 hp.2.1) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_reverse] at hal hbl
  rw [List.getElem?_reverse hal] at ha
  rw [List.getElem?_reverse hbl] at hb
  rw [ip_adj hp ha hb]
  omega
theorem ip_tail {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    (hne : p ≠ []) : Main.IsInducedPath G p := by
  have := ip_drop hp (n := 1) (by simp; exact List.length_pos_iff.2 hne)
  simpa using this
theorem ip_head_adj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : p.head? = some x) : G.Adj v x := by
  rw [List.head?_eq_getElem?] at hx
  exact (ip_adj hp (a := 0) (b := 1) (by simp) (by simpa using hx)).2 (Or.inl rfl)
theorem ip_head_nadj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : x ∈ p) (hx' : p.head? ≠ some x) : ¬ G.Adj v x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [ip_adj hp (a := 0) (b := i + 1) (by simp) (by simp [List.getElem?_eq_getElem hi])]
  intro h
  rcases h with h | h
  · apply hx'
    have : i = 0 := by omega
    subst this
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
  · omega
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : Main.IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    Main.IsInducedPath G (w :: l) := by
  refine ip_of (by simp) (List.nodup_cons.2 ⟨hw, h.2.1⟩) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b
  · simp at ha hb; subst ha; subst hb; simp
  · simp at ha hb; subst ha
    rw [hadj z (mem_of_get hb), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 hb h0
      omega
    · intro h0
      have : b = 0 := by omega
      subst this; exact hb
  · simp at ha hb; subst hb
    rw [G.adj_comm, hadj y (mem_of_get ha), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 ha h0
      omega
    · intro h0
      have : a = 0 := by omega
      subst this; exact ha
  · simp at ha hb
    rw [ip_adj h ha hb]
    omega
theorem two_le_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hne : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hne
  · simp
theorem conn_of_ip {G : SimpleGraph V} {L : List V} (hL : Main.IsInducedPath G L) :
    Main.IsConnectedSet G {x | x ∈ L} := by
  have h0 : 0 < L.length := List.length_pos_iff.2 hL.1
  have key : ∀ i (hi : i < L.length), (G.induce {x | x ∈ L}).Reachable
      ⟨L[0], List.getElem_mem h0⟩ ⟨L[i], List.getElem_mem hi⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj]
      exact (ip_adj hL (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).2 (Or.inl rfl)
  intro u hu w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  exact (key i hi).symm.trans (key j hj)
theorem first_hit {P : List V} {T : Set V} {v w : V} (hv : P.head? = some v) (hvT : v ∉ T)
    (hw : w ∈ P) (hwT : w ∈ T) :
    ∃ k, 0 < k ∧ k < P.length ∧ (∀ x ∈ P.take k, x ∉ T) ∧ ∃ x, P[k]? = some x ∧ x ∈ T := by
  classical
  have hex : ∃ k : ℕ, ∃ x : V, P[k]? = some x ∧ x ∈ T := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨i, _, List.getElem?_eq_getElem hi, hwT⟩
  set k := Nat.find hex with hkdef
  obtain ⟨x, hx, hxT⟩ := Nat.find_spec hex
  refine ⟨k, ?_, lt_of_get hx, ?_, x, hx, hxT⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [hkdef] at h
      rw [h, ← List.head?_eq_getElem?, hv] at hx
      cases hx; exact hvT hxT
    · exact h
  · intro y hy hyT
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_take] at hp
    split_ifs at hp with h1
    exact Nat.find_min hex h1 ⟨y, hp, hyT⟩
theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption
end basics
section strip
variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}
theorem rung_cls {r : List V} (hr : OddPrism.IsRung G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) :
    Main.IsInducedPath G r ∧ a ∈ A ∧ b ∈ B ∧ ∀ y ∈ r, y = a ∨ y = b ∨ y ∈ C := by
  obtain ⟨hip, a', b', ha', hb', haA, hbB, hC⟩ := hr
  rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
  refine ⟨hip, haA, hbB, fun y hy => ?_⟩
  by_cases h1 : y = a
  · exact Or.inl h1
  by_cases h2 : y = b
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (hC y hy h1 h2))
theorem rung_mem (hS : OddPrism.IsStepConnected G A C B) {r : List V}
    (hr : OddPrism.IsRung G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    (y ∈ A ↔ y = a) ∧ (y ∈ B ↔ y = b) ∧ y ∈ A ∪ B ∪ C := by
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  obtain ⟨-, haA, hbB, hc⟩ := rung_cls hr ha hb
  rcases hc y hy with h | h | h
  · subst h
    exact ⟨⟨fun _ => rfl, fun _ => haA⟩, ⟨fun h => absurd h (Set.disjoint_left.1 hAB haA),
      fun h => absurd (h ▸ hbB) (Set.disjoint_left.1 hAB haA)⟩, Or.inl (Or.inl haA)⟩
  · subst h
    exact ⟨⟨fun h => absurd hbB (Set.disjoint_left.1 hAB h),
      fun h => absurd hbB (Set.disjoint_left.1 hAB (h ▸ haA))⟩, ⟨fun _ => rfl, fun _ => hbB⟩,
      Or.inl (Or.inr hbB)⟩
  · refine ⟨⟨fun h' => absurd h (Set.disjoint_left.1 hAC h'), fun h' => ?_⟩,
      ⟨fun h' => absurd h (Set.disjoint_left.1 hBC h'), fun h' => ?_⟩, Or.inr h⟩
    · subst h'; exact absurd h (Set.disjoint_left.1 hAC haA)
    · subst h'; exact absurd h (Set.disjoint_left.1 hBC hbB)
theorem step_symm {r1 r2 : List V} (h : OddPrism.IsStep G A C B r1 r2) :
    OddPrism.IsStep G A C B r2 r1 := by
  obtain ⟨h1, h2, hd, ha⟩ := h
  refine ⟨h2, h1, fun x hx hx' => hd x hx' hx, fun x hx y hy => ?_⟩
  rw [G.adj_comm, ha y hy x hx]
  tauto
theorem rung_ends {r : List V} (hr : OddPrism.IsRung G A C B r) :
    ∃ a b, r.head? = some a ∧ r.getLast? = some b := by
  obtain ⟨-, a, b, ha, hb, -⟩ := hr
  exact ⟨a, b, ha, hb⟩
theorem step_adj (hS : OddPrism.IsStepConnected G A C B) {r1 r2 : List V}
    (h : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) {x y : V} (hx : x ∈ r1)
    (hy : y ∈ r2) : G.Adj x y ↔ (x = a1 ∧ y = a2) ∨ (x = b1 ∧ y = b2) := by
  rw [h.2.2.2 x hx y hy, ha1, hb1, ha2, hb2]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem ban_facts {r : List V} (hr : OddPrism.IsBanister G A C B r) {a b : V}
    (ha : r.head? = some a) (hb : r.getLast? = some b) :
    Main.IsInducedPath G r ∧ (∀ x ∈ r, x ∉ A ∪ B ∪ C) ∧ OddPrism.IsLeftStar G A C B a ∧
      OddPrism.IsRightStar G A C B b ∧
      ∀ x ∈ r, x ≠ a → x ≠ b → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
  obtain ⟨hip, hout, a', b', ha', hb', hl, hrr, hint⟩ := hr
  rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
  exact ⟨hip, hout, hl, hrr, hint⟩
theorem ban_ne (hS : OddPrism.IsStepConnected G A C B) {a b : V}
    (hl : OddPrism.IsLeftStar G A C B a) (hr : OddPrism.IsRightStar G A C B b) : a ≠ b := by
  obtain ⟨-, -, -, -, ⟨y, hy⟩, -⟩ := hS.1
  rintro rfl
  exact hl.2.2 y (Or.inl hy) (hr.2.1 y hy)
theorem ban_rung_adj (hS : OddPrism.IsStepConnected G A C B) {r0 r : List V}
    (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    (hr : OddPrism.IsRung G A C B r) {a b : V} (ha : r.head? = some a) (hb : r.getLast? = some b)
    {x y : V} (hx : x ∈ r0) (hy : y ∈ r) :
    G.Adj x y ↔ (x = a0 ∧ y = a) ∨ (x = b0 ∧ y = b) := by
  obtain ⟨-, hout, hl, hrr, hint⟩ := ban_facts hr0 ha0 hb0
  have hne := ban_ne hS hl hrr
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hb hy
  by_cases h1 : x = a0
  · subst h1
    have : G.Adj x y ↔ y ∈ A := by
      constructor
      · intro h
        rcases hyS with (h' | h') | h'
        · exact h'
        · exact absurd h (hl.2.2 y (Or.inl h'))
        · exact absurd h (hl.2.2 y (Or.inr h'))
      · exact fun h => hl.2.1 y h
    rw [this, hyA]
    constructor
    · exact fun h => Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hne
  by_cases h2 : x = b0
  · subst h2
    have : G.Adj x y ↔ y ∈ B := by
      constructor
      · intro h
        rcases hyS with (h' | h') | h'
        · exact absurd h (hrr.2.2 y (Or.inl h'))
        · exact h'
        · exact absurd h (hrr.2.2 y (Or.inr h'))
      · exact fun h => hrr.2.1 y h
    rw [this, hyB]
    constructor
    · exact fun h => Or.inr ⟨rfl, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm hne
      · exact h
  · constructor
    · intro h; exact absurd h (hint x hx h1 h2 y hyS)
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h h1
      · exact absurd h h2
theorem prism_of (hS : OddPrism.IsStepConnected G A C B) {r0 r1 r2 : List V}
    (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) :
    SPGT.IsPrism G ![r0, r1, r2] := by
  obtain ⟨hip0, hout, hl, hrr, hint⟩ := ban_facts hr0 ha0 hb0
  have hne := ban_ne hS hl hrr
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  obtain ⟨hAB, -⟩ := hS.1
  have n1 : a1 ≠ b1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have n2 : a2 ≠ b2 := fun h => Set.disjoint_left.1 hAB ha2A (h ▸ hb2B)
  have m1 : ∀ x ∈ r1, x ∉ r0 := fun x hx hx0 =>
    hout x hx0 (rung_mem hS hst.1 ha1 hb1 hx).2.2
  have m2 : ∀ x ∈ r2, x ∉ r0 := fun x hx hx0 =>
    hout x hx0 (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have c01 := fun {x y : V} (hx : x ∈ r0) (hy : y ∈ r1) =>
    ban_rung_adj hS hr0 ha0 hb0 hst.1 ha1 hb1 hx hy
  have c02 := fun {x y : V} (hx : x ∈ r0) (hy : y ∈ r2) =>
    ban_rung_adj hS hr0 ha0 hb0 hst.2.1 ha2 hb2 hx hy
  have c12 := fun {x y : V} (hx : x ∈ r1) (hy : y ∈ r2) =>
    step_adj hS hst ha1 hb1 ha2 hb2 hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hip0, two_le_of_ne ha0 hb0 hne⟩
    · exact ⟨hip1, two_le_of_ne ha1 hb1 n1⟩
    · exact ⟨hip2, two_le_of_ne ha2 hb2 n2⟩
  · intro i j hij x hx hx'
    fin_cases i <;> fin_cases j <;> simp at hij hx hx'
    · exact m1 x hx' hx
    · exact m2 x hx' hx
    · exact m1 x hx hx'
    · exact hst.2.2.1 x hx hx'
    · exact m2 x hx hx'
    · exact hst.2.2.1 x hx' hx
  · intro i j hij x hx y hy
    fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢ <;>
      simp only [ha0, hb0, ha1, hb1, ha2, hb2, Option.some.injEq]
    · rw [c01 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [c02 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c01 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [c12 hx hy]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c02 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
    · rw [G.adj_comm, c12 hy hx]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
end strip
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section l11
variable {V : Type*}
theorem last_tail {v b : V} {P : List V} (h : (v :: P).getLast? = some b) (hne : P ≠ []) :
    P.getLast? = some b := by
  obtain ⟨x, P'', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.getLast?_cons_cons] at h; exact h
theorem l24 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Main.IsBerge G) (v : V)
    (Q0 Q1 Q2 : List V) (h0 h1 h2 : V)
    (p0 : Main.IsInducedPath G Q0) (p1 : Main.IsInducedPath G Q1) (p2 : Main.IsInducedPath G Q2)
    (e0 : Q0.head? = some h0) (e1 : Q1.head? = some h1) (e2 : Q2.head? = some h2)
    (d01 : ∀ x ∈ Q0, x ∉ Q1) (d02 : ∀ x ∈ Q0, x ∉ Q2) (d12 : ∀ x ∈ Q1, x ∉ Q2)
    (c01 : ∀ x ∈ Q0, ∀ y ∈ Q1, (G.Adj x y ↔ x = h0 ∧ y = h1))
    (c02 : ∀ x ∈ Q0, ∀ y ∈ Q2, (G.Adj x y ↔ x = h0 ∧ y = h2))
    (c12 : ∀ x ∈ Q1, ∀ y ∈ Q2, (G.Adj x y ↔ x = h1 ∧ y = h2))
    (v0 : ∃ x ∈ Q0, G.Adj v x) (v1 : ∃ x ∈ Q1, G.Adj v x) (v2 : ∃ x ∈ Q2, G.Adj v x) :
    (G.Adj v h0 ∧ G.Adj v h1) ∨ (G.Adj v h0 ∧ G.Adj v h2) ∨ (G.Adj v h1 ∧ G.Adj v h2) := by
  have := SPGT.Tools.lemma_2_4 G hG v ![h0, h1, h2] ![Q0, Q1, Q2]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i j hij x hx hx'
      fin_cases i <;> fin_cases j <;> simp at hij hx hx'
      · exact d01 x hx hx'
      · exact d02 x hx hx'
      · exact d01 x hx' hx
      · exact d12 x hx hx'
      · exact d02 x hx' hx
      · exact d12 x hx' hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · exact c01 x hx y hy
      · exact c02 x hx y hy
      · rw [G.adj_comm, c01 y hy x hx, and_comm]
      · exact c12 x hx y hy
      · rw [G.adj_comm, c02 y hy x hx, and_comm]
      · rw [G.adj_comm, c12 y hy x hx, and_comm])
    (by intro i; fin_cases i <;> assumption)
  obtain ⟨i, j, hij, hi, hj⟩ := this
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto
variable {G : SimpleGraph V} {A C B : Set V}
theorem rstar_rung_adj (hS : OddPrism.IsStepConnected G A C B) {b0 : V}
    (hb : OddPrism.IsRightStar G A C B b0) {r : List V} (hr : OddPrism.IsRung G A C B r)
    {a b : V} (ha : r.head? = some a) (hbl : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    G.Adj b0 y ↔ y = b := by
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hbl hy
  rw [← hyB]
  constructor
  · intro h
    rcases hyS with (h' | h') | h'
    · exact absurd h (hb.2.2 y (Or.inl h'))
    · exact h'
    · exact absurd h (hb.2.2 y (Or.inr h'))
  · exact fun h => hb.2.1 y h
theorem lstar_rung_adj (hS : OddPrism.IsStepConnected G A C B) {a0 : V}
    (hl : OddPrism.IsLeftStar G A C B a0) {r : List V} (hr : OddPrism.IsRung G A C B r)
    {a b : V} (ha : r.head? = some a) (hbl : r.getLast? = some b) {y : V} (hy : y ∈ r) :
    G.Adj a0 y ↔ y = a := by
  obtain ⟨hyA, hyB, hyS⟩ := rung_mem hS hr ha hbl hy
  rw [← hyA]
  constructor
  · intro h
    rcases hyS with (h' | h') | h'
    · exact h'
    · exact absurd h (hl.2.2 y (Or.inl h'))
    · exact absurd h (hl.2.2 y (Or.inr h'))
  · exact fun h => hl.2.1 y h
theorem link_b [Fintype V] [DecidableEq V] (hG : Main.IsBerge G)
    (hS : OddPrism.IsStepConnected G A C B) {b0 : V} (hb0 : OddPrism.IsRightStar G A C B b0)
    {v : V} {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvb0 : v ≠ b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, y ≠ a1 ∧ G.Adj v y) (h2 : ∃ y ∈ r2, G.Adj v y) :
    (G.Adj v b0 ∧ G.Adj v b1) ∨ (G.Adj v b0 ∧ G.Adj v b2) ∨ (G.Adj v b1 ∧ G.Adj v b2) := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  cases P with
  | nil => simp at hPv
  | cons w P' =>
  simp only [List.head?_cons, Option.some.injEq] at hPv
  subst w
  cases r1 with
  | nil => simp at ha1
  | cons w1 r1' =>
  simp only [List.head?_cons, Option.some.injEq] at ha1
  subst w1
  have hP'ne : P' ≠ [] := by rintro rfl; simp at hPb; exact hvb0 hPb
  have hr1ne : r1' ≠ [] := by
    rintro rfl; simp at hb1; subst hb1; exact Set.disjoint_left.1 hAB ha1A hb1B
  have hvP' : v ∉ P' := (List.nodup_cons.1 hP.2.1).1
  have ha1r : a1 ∉ r1' := (List.nodup_cons.1 hip1.2.1).1
  have hPb' := last_tail hPb hP'ne
  have hb1' := last_tail hb1 hr1ne
  have hS1 : ∀ x ∈ r1', x ∈ A ∪ B ∪ C := fun x hx =>
    (rung_mem hS hst.1 rfl hb1 (List.mem_cons_of_mem _ hx)).2.2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hPo : ∀ x ∈ P', x ∉ A ∪ B ∪ C := fun x hx => hPout x (List.mem_cons_of_mem _ hx)
  have cP : ∀ x ∈ P', x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := fun x hx hxb =>
    hPint x (List.mem_cons_of_mem _ hx) (fun h => hvP' (h ▸ hx)) hxb
  refine l24 G hG v P'.reverse r1'.reverse r2.reverse b0 b1 b2 (ip_rev (ip_tail hP hP'ne))
    (ip_rev (ip_tail hip1 hr1ne)) (ip_rev hip2) (by rw [List.head?_reverse]; exact hPb')
    (by rw [List.head?_reverse]; exact hb1') (by rw [List.head?_reverse]; exact hb2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'; exact hPo x hx (hS1 x hx')
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'; exact hPo x hx (hS2 x hx')
  · intro x hx hx'; rw [List.mem_reverse] at hx hx'
    exact hst.2.2.1 x (List.mem_cons_of_mem _ hx) hx'
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    by_cases hxb : x = b0
    · subst hxb
      rw [rstar_rung_adj hS hb0 hst.1 rfl hb1 (List.mem_cons_of_mem _ hy)]; simp
    · constructor
      · intro h; exact absurd h (cP x hx hxb y (hS1 y hy))
      · rintro ⟨h, -⟩; exact absurd h hxb
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    by_cases hxb : x = b0
    · subst hxb
      rw [rstar_rung_adj hS hb0 hst.2.1 ha2 hb2 hy]; simp
    · constructor
      · intro h; exact absurd h (cP x hx hxb y (hS2 y hy))
      · rintro ⟨h, -⟩; exact absurd h hxb
  · intro x hx y hy; rw [List.mem_reverse] at hx hy
    rw [step_adj hS hst rfl hb1 ha2 hb2 (List.mem_cons_of_mem _ hx) hy]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact absurd (h ▸ hx) ha1r
      · exact h
    · exact Or.inr
  · obtain ⟨x, hx⟩ := List.exists_cons_of_ne_nil hP'ne
    obtain ⟨P'', rfl⟩ := hx
    exact ⟨x, by simp, ip_head_adj hP rfl⟩
  · obtain ⟨y, hy, hya, hvy⟩ := h1
    rcases List.mem_cons.1 hy with h | h
    · exact absurd h hya
    · exact ⟨y, List.mem_reverse.2 h, hvy⟩
  · obtain ⟨y, hy, hvy⟩ := h2
    exact ⟨y, List.mem_reverse.2 hy, hvy⟩
theorem claimA [Fintype V] [DecidableEq V] (hG : Main.IsBerge G)
    (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    (hS : OddPrism.IsStepConnected G A C B) {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0)
    {a0 b0 : V} (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {v : V} (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a0)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvr0 : v ∉ r0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, G.Adj v y) : ∃ y ∈ r2, G.Adj v y := by
  by_contra hno
  push Not at hno
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS1 : ∀ x ∈ r1, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.1 ha1 hb1 hx).2.2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  obtain ⟨k, hk0, hkl, htake, x, hx, hxr0⟩ :=
    first_hit (T := {x | x ∈ r0}) hPv hvr0 (List.mem_of_getLast? hPb) (List.mem_of_getLast? hb0)
  set F : Set V := {x | x ∈ P.take k} with hFdef
  have hFP : ∀ f ∈ F, f ∈ P := fun f hf => List.mem_of_mem_take hf
  have hFr0 : ∀ f ∈ F, f ∉ r0 := fun f hf => htake f hf
  have hFS : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, G.Adj f s → f = v := by
    intro f hf s hs h
    by_contra hfv
    exact hPint f (hFP f hf) hfv (fun h' => hFr0 f hf (h' ▸ List.mem_of_getLast? hb0)) s hs h
  have hFB : ∀ f ∈ F, ∀ s ∈ B, ¬ G.Adj f s := by
    intro f hf s hs h
    have := hFS f hf s (Or.inl (Or.inr hs)) h
    subst this; exact hvB s hs h
  have hvF : v ∈ F := by
    show v ∈ P.take k
    rw [List.mem_iff_getElem?]
    exact ⟨0, by rw [List.getElem?_take, if_pos hk0, ← List.head?_eq_getElem?, hPv]⟩
  have hK := prism_of hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2
  have haK : ∀ i, (![r0, r1, r2] i).head? = some (![a0, a1, a2] i) := by
    intro i; fin_cases i <;> simpa
  have hbK : ∀ i, (![r0, r1, r2] i).getLast? = some (![b0, b1, b2] i) := by
    intro i; fin_cases i <;> simpa
  have hFK : ∀ f ∈ F, f ∉ S10.pverts ![r0, r1, r2] := by
    rintro f hf ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · exact hFr0 f hf hi
    · exact (hPout f (hFP f hf)).1 (hS1 f hi)
    · exact (hPout f (hFP f hf)).1 (hS2 f hi)
  have hFc : Main.IsConnectedSet G F := conn_of_ip (ip_take hP hk0)
  have hmaj : ∀ f ∈ F, ¬ S10.IsMajor G ![a0, a1, a2] ![b0, b1, b2] f := by
    rintro f hf ⟨-, i, j, hij, hi, hj⟩
    have n1 := hFB f hf b1 hb1B
    have n2 := hFB f hf b2 hb2B
    fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
  have d01 : ∀ y ∈ r0, y ∉ r1 := fun y hy hy' => hout0 y hy (hS1 y hy')
  have d02 : ∀ y ∈ r0, y ∉ r2 := fun y hy hy' => hout0 y hy (hS2 y hy')
  have d12 : ∀ y ∈ r1, y ∉ r2 := hst.2.2.1
  have hxatt : x ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F := by
    refine ⟨⟨0, by simpa using hxr0⟩, ?_⟩
    obtain ⟨z, hz⟩ : ∃ z, P[k - 1]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨z, ?_, (ip_adj hP hz hx).2 (Or.inl (by omega))⟩
    show z ∈ P.take k
    rw [List.mem_iff_getElem?]
    exact ⟨k - 1, by rw [List.getElem?_take, if_pos (by omega)]; exact hz⟩
  have hxa0 : x ≠ a0 := (hPout x (mem_of_get hx)).2
  obtain ⟨y1, hy1, hvy1⟩ := h1
  have hy1b : y1 ≠ b1 := by rintro rfl; exact hvB _ hb1B hvy1
  have hyatt : y1 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F :=
    ⟨⟨1, by simpa using hy1⟩, v, hvF, hvy1⟩
  have hloc : ¬ S10.IsLocal ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2]
      (S10.attach G (S10.pverts ![r0, r1, r2]) F) := by
    rintro (⟨i, hi⟩ | hA | hB)
    · fin_cases i
      · exact d01 y1 (by simpa using hi hyatt) hy1
      · exact d01 x hxr0 (by simpa using hi hxatt)
      · exact d02 x hxr0 (by simpa using hi hxatt)
    · obtain ⟨j, hj⟩ := hA hxatt
      fin_cases j <;> simp at hj
      · exact hxa0 hj.symm
      · exact d01 x hxr0 (hj ▸ List.mem_of_mem_head? ha1)
      · exact d02 x hxr0 (hj ▸ List.mem_of_mem_head? ha2)
    · obtain ⟨j, hj⟩ := hB hyatt
      fin_cases j <;> simp at hj
      · exact d01 y1 (hj ▸ List.mem_of_getLast? hb0) hy1
      · exact hy1b hj.symm
      · exact d12 y1 hy1 (hj ▸ List.mem_of_getLast? hb2)
  have hl : ∀ z ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F, z ∉ ![r0, r1, r2] 2 := by
    rintro z ⟨-, f, hf, hfz⟩ hz
    simp at hz
    have := hFS f hf z (hS2 z hz) hfz
    subst this
    exact hno z hz hfz
  obtain ⟨-, heq⟩ := SPGT.S10.lemma_10_4 G hG ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2] hK haK hbK
    hnd F hFK hFc (fun _ => hmaj) hloc 2 hl
  have hb1att : b1 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) F := by
    rw [heq]; exact ⟨1, by decide, Or.inr rfl⟩
  obtain ⟨-, f, hf, hfb⟩ := hb1att
  exact hFB f hf b1 hb1B hfb
end l11
end SPGT.S13CL
namespace SPGT.S13CL
open StrongPerfectGraph
section m111
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem claim1 (hG : Main.IsBerge G) (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    (hS : OddPrism.IsStepConnected G A C B) {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0)
    {a0 b0 : V} (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {v : V} (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a0)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) (hvr0 : v ∉ r0)
    (hvb0 : v ≠ b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (h1 : ∃ y ∈ r1, G.Adj v y) :
    G.Adj v a1 ∧ G.Adj v a2 ∧ (∀ y ∈ r1, G.Adj v y → y = a1) ∧ (∀ y ∈ r2, G.Adj v y → y = a2) := by
  obtain ⟨-, -, -, hrs0, -⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨-, -, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨-, -, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hPout' : ∀ x ∈ P, x ∉ A ∪ B ∪ C := fun x hx => (hPout x hx).1
  have h2 := claimA hG hnd hS hr0 ha0 hb0 hvB hP hPv hPb hPout hPint hvr0 hst ha1 hb1 ha2 hb2 h1
  have B1 : ∀ y ∈ r1, G.Adj v y → y = a1 := by
    intro y hy hvy
    by_contra hya
    have := link_b hG hS hrs0 hP hPv hPb hPout' hPint hvb0 hst ha1 hb1 ha2 hb2 ⟨y, hy, hya, hvy⟩ h2
    have n1 := hvB b1 hb1B
    have n2 := hvB b2 hb2B
    tauto
  have B2 : ∀ y ∈ r2, G.Adj v y → y = a2 := by
    intro y hy hvy
    by_contra hya
    have := link_b hG hS hrs0 hP hPv hPb hPout' hPint hvb0 (step_symm hst) ha2 hb2 ha1 hb1
      ⟨y, hy, hya, hvy⟩ h1
    have n1 := hvB b1 hb1B
    have n2 := hvB b2 hb2B
    tauto
  obtain ⟨y, hy, hvy⟩ := h1
  obtain ⟨z, hz, hvz⟩ := h2
  refine ⟨?_, ?_, B1, B2⟩
  · rw [← B1 y hy hvy]; exact hvy
  · rw [← B2 z hz hvz]; exact hvz
theorem main111 (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hS : OddPrism.IsStepConnected G A C B)
    (r₀ : List V) (hr₀ : OddPrism.IsBanister G A C B r₀) (a₀ b₀ : V)
    (ha₀ : r₀.head? = some a₀) (hb₀ : r₀.getLast? = some b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C) (hvAC : ∃ x ∈ A ∪ C, G.Adj v x) (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    (P : List V) (hP : OddPrism.IsInducedPath G P) (hPv : P.head? = some v)
    (hPb : P.getLast? = some b₀)
    (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a₀)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) :
    OddPrism.IsLeftStar G A C B v := by
  have hG' : Main.IsBerge G := hG
  have hnd := not_nd_of_not_appearsIn G hK4
  have hP' : Main.IsInducedPath G P := hP
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr₀ ha₀ hb₀
  have hvb0 : v ≠ b₀ := by
    rintro rfl; obtain ⟨x, hx, hvx⟩ := hvAC; exact hrs0.2.2 x hx hvx
  have hvr0 : v ∉ r₀ := by
    intro hm
    obtain ⟨x, hx, hvx⟩ := hvAC
    by_cases h1 : v = a₀
    · exact (hPout v (List.mem_of_mem_head? hPv)).2 h1
    refine hint0 v hm h1 hvb0 x ?_ hvx
    rcases hx with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have c1 := fun {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) (h1 : ∃ y ∈ r1, G.Adj v y) =>
    claim1 hG' hnd hS hr₀ ha₀ hb₀ hvB hP' hPv hPb hPout hPint hvr0 hvb0 hst ha1 hb1 ha2 hb2 h1
  have noC : ∀ c ∈ C, ¬ G.Adj v c := by
    intro c hc hvc
    obtain ⟨r1, r2, hst, hc'⟩ := hS.2.1 c (Or.inr hc)
    obtain ⟨a1, b1, ha1, hb1⟩ := rung_ends hst.1
    obtain ⟨a2, b2, ha2, hb2⟩ := rung_ends hst.2.1
    obtain ⟨-, ha1A, -, -⟩ := rung_cls hst.1 ha1 hb1
    obtain ⟨-, ha2A, -, -⟩ := rung_cls hst.2.1 ha2 hb2
    rcases hc' with hc' | hc'
    · have := (c1 hst ha1 hb1 ha2 hb2 ⟨c, hc', hvc⟩).2.2.1 c hc' hvc
      subst this; exact Set.disjoint_left.1 hAC ha1A hc
    · have := (c1 (step_symm hst) ha2 hb2 ha1 hb1 ⟨c, hc', hvc⟩).2.2.1 c hc' hvc
      subst this; exact Set.disjoint_left.1 hAC ha2A hc
  have compA : ∀ a ∈ A, G.Adj v a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haA, hva⟩ := hcon
    obtain ⟨a', ha'A, hva'⟩ : ∃ a' ∈ A, G.Adj v a' := by
      obtain ⟨x, hx, hvx⟩ := hvAC
      rcases hx with hx | hx
      · exact ⟨x, hx, hvx⟩
      · exact absurd hvx (noC x hx)
    classical
    obtain ⟨r1, r2, hst, ⟨x, hxX, hx1⟩, ⟨y, hyY, hy2⟩⟩ :=
      hS.2.2.1 {z | z ∈ A ∧ G.Adj v z} {z | z ∈ A ∧ ¬ G.Adj v z} ⟨a', ha'A, hva'⟩ ⟨a, haA, hva⟩
        (Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2)
        (by ext z; by_cases h : G.Adj v z <;> simp [h])
    obtain ⟨a1, b1, ha1, hb1⟩ := rung_ends hst.1
    obtain ⟨a2, b2, ha2, hb2⟩ := rung_ends hst.2.1
    rw [ha1] at hx1; cases hx1
    rw [ha2] at hy2; cases hy2
    exact hyY.2 (c1 hst ha1 hb1 ha2 hb2 ⟨x, List.mem_of_mem_head? ha1, hxX.2⟩).2.1
  exact ⟨hv, compA, fun x hx => hx.elim (hvB x) (noC x)⟩
end m111
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section lib3
variable {V : Type*} {G : SimpleGraph V}
theorem ip_snoc {l : List V} {w : V} (h : Main.IsInducedPath G l) (hw : w ∉ l)
    (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) : Main.IsInducedPath G (l ++ [w]) := by
  have := ip_rev (ip_cons (ip_rev h) (by simpa using hw) (fun x hx => by
    rw [List.head?_reverse, G.adj_comm]; exact hadj x (List.mem_reverse.1 hx)))
  simpa using this
theorem ip_single (w : V) : Main.IsInducedPath G [w] := by
  refine ip_of (by simp) (by simp) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b <;> simp at ha hb
  subst ha; subst hb; simp
theorem list_apex (hG : Main.IsBerge G) {L : List V} (hL : Main.IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath hL x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega
end lib3
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section rw
variable {V : Type*}
def RW (G : SimpleGraph V) (X : Set V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X)
theorem RW.refl' (G : SimpleGraph V) (X : Set V) (u : V) : RW G X u u :=
  Relation.ReflTransGen.refl
theorem RW.single' {G : SimpleGraph V} {X : Set V} {u v : V} (h : G.Adj u v) (hu : u ∈ X)
    (hv : v ∈ X) : RW G X u v :=
  Relation.ReflTransGen.single ⟨h, hu, hv⟩
theorem RW.trans' {G : SimpleGraph V} {X : Set V} {u v w : V} (h1 : RW G X u v)
    (h2 : RW G X v w) : RW G X u w :=
  Relation.ReflTransGen.trans h1 h2
theorem RW.symm' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) : RW G X v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
theorem RW.mono' {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (h : RW G X u v) :
    RW G Y u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hbc.1, hXY hbc.2.1, hXY hbc.2.2⟩
theorem RW.closed' {G : SimpleGraph V} {X Y : Set V}
    (hY : ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y) {u v : V} (h : RW G X u v) (hu : u ∈ Y) :
    v ∈ Y := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hY _ ih _ hbc.2.2 hbc.1
theorem RW.mem' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X) :
    v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.2
theorem RW_of_walk {G : SimpleGraph V} {X : Set V} :
    ∀ {x y : X} (p : (G.induce X).Walk x y), RW G X x.1 y.1
  | _, _, .nil => Relation.ReflTransGen.refl
  | x, _, .cons (v := z) h p => Relation.ReflTransGen.head ⟨h, x.2, z.2⟩ (RW_of_walk p)
theorem reach_of_RW {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X)
    (hv : v ∈ X) : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    have hb : b ∈ X := hbc.2.1
    refine (ih hb).trans ?_
    have : (G.induce X).Adj ⟨b, hb⟩ ⟨c, hv⟩ := hbc.1
    exact this.reachable
theorem conn_iff_RW {G : SimpleGraph V} {X : Set V} :
    StrongPerfectGraph.Main.IsConnectedSet G X ↔ ∀ u ∈ X, ∀ v ∈ X, RW G X u v := by
  constructor
  · intro h u hu v hv
    obtain ⟨p⟩ := h u hu v hv
    exact RW_of_walk p
  · intro h u hu v hv
    exact reach_of_RW (h u hu v hv) hu hv
theorem conn_of_root {G : SimpleGraph V} {X : Set V} (x₀ : V)
    (h : ∀ v ∈ X, RW G X x₀ v) : StrongPerfectGraph.Main.IsConnectedSet G X :=
  conn_iff_RW.mpr fun u hu v hv => (h u hu).symm'.trans' (h v hv)
def compOf (G : SimpleGraph V) (X : Set V) (v : V) : Set V := {w | w ∈ X ∧ RW G X v w}
theorem compOf_sub (G : SimpleGraph V) (X : Set V) (v : V) : compOf G X v ⊆ X :=
  fun _ h => h.1
theorem self_mem_compOf {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    v ∈ compOf G X v := ⟨hv, Relation.ReflTransGen.refl⟩
theorem compOf_conn (G : SimpleGraph V) (X : Set V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G (compOf G X v) := by
  rw [conn_iff_RW]
  have key : ∀ w ∈ compOf G X v, RW G (compOf G X v) v w := by
    intro w hw
    obtain ⟨hwX, hr⟩ := hw
    have : ∀ y, RW G X v y → y ∈ X → RW G (compOf G X v) v y := by
      intro y hy
      induction hy with
      | refl => intro hv; exact Relation.ReflTransGen.refl
      | @tail b c hvb hbc ih =>
        intro _
        have hbX : b ∈ X := hbc.2.1
        refine Relation.ReflTransGen.tail (ih hbX) ⟨hbc.1, ⟨hbX, hvb⟩, ⟨hbc.2.2, ?_⟩⟩
        exact Relation.ReflTransGen.tail hvb hbc
    exact this w hr hwX
  intro u hu w hw
  exact (key u hu).symm'.trans' (key w hw)
theorem compOf_adj {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (hb : b ∈ X) (hab : G.Adj a b) : b ∈ compOf G X v :=
  ⟨hb, Relation.ReflTransGen.tail ha.2 ⟨hab, ha.1, hb⟩⟩
theorem compOf_RW {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (h : RW G X a b) : b ∈ compOf G X v :=
  ⟨h.mem' ha.1, ha.2.trans' h⟩
theorem compOf_symm {G : SimpleGraph V} {X : Set V} {v w : V} (hw : w ∈ compOf G X v)
    (hv : v ∈ X) : v ∈ compOf G X w := ⟨hv, hw.2.symm'⟩
theorem compOf_isComponent {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    StrongPerfectGraph.Main.IsComponentOf G X (compOf G X v) := by
  refine ⟨⟨v, self_mem_compOf hv⟩, compOf_sub G X v, compOf_conn G X v, ?_⟩
  intro D hCD hDX hD d hd
  have := (conn_iff_RW.mp hD) v (hCD (self_mem_compOf hv)) d hd
  exact ⟨hDX hd, this.mono' hDX⟩
theorem comp_eq_of_conn {G : SimpleGraph V} {X C : Set V}
    (hX : StrongPerfectGraph.Main.IsConnectedSet G X)
    (hC : StrongPerfectGraph.Main.IsComponentOf G X C) : X ⊆ C :=
  hC.2.2.2 X hC.2.1 le_rfl hX
theorem conn_insert {G : SimpleGraph V} {F : Set V} {a f : V}
    (hF : StrongPerfectGraph.Main.IsConnectedSet G F) (hf : f ∈ F) (haf : G.Adj a f) :
    StrongPerfectGraph.Main.IsConnectedSet G (insert a F) := by
  apply conn_of_root f
  intro v hv
  rcases hv with rfl | hv
  · exact RW.single' haf.symm (Or.inr hf) (Or.inl rfl)
  · exact ((conn_iff_RW.mp hF) f hf v hv).mono' (Set.subset_insert _ _)
theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega
theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, Main.IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2
end rw
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section h114
variable {V : Type*} {G : SimpleGraph V}
theorem berge_compl (h : Main.IsBerge G) : Main.IsBerge Gᶜ := ⟨h.2, by simpa using h.1⟩
theorem ip_append {L1 L2 : List V} (h1 : Main.IsInducedPath G L1) (h2 : Main.IsInducedPath G L2)
    (hd : ∀ x ∈ L1, x ∉ L2)
    (hc : ∀ x ∈ L1, ∀ y ∈ L2, G.Adj x y ↔ L1.getLast? = some x ∧ L2.head? = some y) :
    Main.IsInducedPath G (L1 ++ L2) := by
  have hn1 := h1.2.1
  have hn2 := h2.2.1
  refine ip_of (by simp [h1.1]) (List.nodup_append.2 ⟨hn1, hn2, fun x hx y hy hxy => hd x hx
    (hxy ▸ hy)⟩) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_append] at hal hbl
  rcases Nat.lt_or_ge a L1.length with ha1 | ha1 <;> rcases Nat.lt_or_ge b L1.length with hb1 | hb1
  · rw [List.getElem?_append_left ha1] at ha
    rw [List.getElem?_append_left hb1] at hb
    exact ip_adj h1 ha hb
  · rw [List.getElem?_append_left ha1] at ha
    rw [List.getElem?_append_right hb1] at hb
    rw [hc y (mem_of_get ha) z (mem_of_get hb), List.getLast?_eq_getElem?,
      List.head?_eq_getElem?]
    constructor
    · rintro ⟨e1, e2⟩
      have := nd_idx hn1 ha e1
      have := nd_idx hn2 hb e2
      omega
    · intro h
      rcases h with h | h
      · have e1 : a = L1.length - 1 := by omega
        have e2 : b - L1.length = 0 := by omega
        subst e1; rw [e2] at hb; exact ⟨ha, hb⟩
      · omega
  · rw [List.getElem?_append_right ha1] at ha
    rw [List.getElem?_append_left hb1] at hb
    rw [G.adj_comm, hc z (mem_of_get hb) y (mem_of_get ha), List.getLast?_eq_getElem?,
      List.head?_eq_getElem?]
    constructor
    · rintro ⟨e1, e2⟩
      have := nd_idx hn1 hb e1
      have := nd_idx hn2 ha e2
      omega
    · intro h
      rcases h with h | h
      · omega
      · have e1 : b = L1.length - 1 := by omega
        have e2 : a - L1.length = 0 := by omega
        subst e1; rw [e2] at ha; exact ⟨hb, ha⟩
  · rw [List.getElem?_append_right ha1] at ha
    rw [List.getElem?_append_right hb1] at hb
    rw [ip_adj h2 ha hb]
    omega
theorem mod_iff {i j n : ℕ} (hi : i < n + 1) (hj : j < n + 1) :
    (i + 1) % (n + 1) = j ↔ (i + 1 = j ∨ (i = n ∧ j = 0)) := by
  by_cases h : i + 1 < n + 1
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = n + 1 := by omega
    rw [this, Nat.mod_self]; omega
theorem head_idx {M : List V} (hnd : M.Nodup) {j : ℕ} (hj : j < M.length) :
    M.head? = some M[j] ↔ j = 0 := by
  rw [List.head?_eq_getElem?]
  constructor
  · intro h; exact (nd_idx hnd h (List.getElem?_eq_getElem hj)).symm
  · rintro rfl; exact List.getElem?_eq_getElem hj
theorem last_idx {M : List V} (hnd : M.Nodup) {j : ℕ} (hj : j < M.length) :
    M.getLast? = some M[j] ↔ j = M.length - 1 := by
  rw [List.getLast?_eq_getElem?]
  constructor
  · intro h; exact (nd_idx hnd h (List.getElem?_eq_getElem hj)).symm
  · intro h; subst h; exact List.getElem?_eq_getElem hj
theorem hole_of_apex {x : V} {M : List V} (hM : Main.IsInducedPath G M) (h3 : 3 ≤ M.length)
    (hx : x ∉ M) (hadj : ∀ w ∈ M, G.Adj x w ↔ M.head? = some w ∨ M.getLast? = some w) :
    Main.IsHole G (x :: M) := by
  have hnd := hM.2.1
  refine ⟨by simp; omega, List.nodup_cons.2 ⟨hx, hnd⟩, ?_⟩
  intro i j
  simp only [List.get_eq_getElem]
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj ⊢
  rw [mod_iff hi hj, mod_iff hj hi]
  rcases i with ⟨_ | i, hi'⟩ <;> rcases j with ⟨_ | j, hj'⟩ <;>
    simp only [List.length_cons] at hi' hj' <;> dsimp only at hi hj ⊢
  · simp; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj _ (List.getElem_mem _), head_idx hnd, last_idx hnd]
    simp only [and_true, true_and]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj _ (List.getElem_mem _), head_idx hnd, last_idx hnd]
    simp only [and_true, true_and]; omega
  · simp only [List.getElem_cons_succ]
    rw [ip_adj hM (List.getElem?_eq_getElem (by simp at hi'; omega))
      (List.getElem?_eq_getElem (by simp at hj'; omega))]
    omega
theorem path_in {X : Set V} (hX : Main.IsConnectedSet G X) {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    ∃ p : List V, Main.IsInducedPath G p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X :=
  path_of_reach G X hu hv (hX u hu v hv)
theorem conn_single (v : V) : Main.IsConnectedSet G {v} := by
  intro u hu w hw
  simp at hu hw; subst hu; subst hw; rfl
end h114
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section n1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem n1_case (hG : Main.IsBerge G) (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    (hS : OddPrism.IsStepConnected G A C B) {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0)
    {a0 b0 : V} (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    {q : V} (hq : q ∉ A ∪ B ∪ C) (hqa0 : G.Adj q a0) (hqb1 : G.Adj q b1) (hqb0 : ¬ G.Adj q b0)
    (hqb2 : ¬ G.Adj q b2) (hqb0' : q ≠ b0)
    {P : List V} (hP : Main.IsInducedPath G P) (hPv : P.head? = some q)
    (hPb : P.getLast? = some b0) (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C)
    (hPint : ∀ x ∈ P, x ≠ q → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) : False := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS1 : ∀ x ∈ r1, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.1 ha1 hb1 hx).2.2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hb1m : b1 ∈ r1 := List.mem_of_getLast? hb1
  have ha0m : a0 ∈ r0 := List.mem_of_mem_head? ha0
  have hqa0' : q ≠ a0 := fun h => by subst h; exact G.loopless.irrefl _ hqa0
  have hqr0 : q ∉ r0 := fun hm => hint0 q hm hqa0' hqb0' b1 (hS1 b1 hb1m) hqb1
  have d01 : ∀ y ∈ r0, y ∉ r1 := fun y hy hy' => hout0 y hy (hS1 y hy')
  have d02 : ∀ y ∈ r0, y ∉ r2 := fun y hy hy' => hout0 y hy (hS2 y hy')
  have hK := prism_of hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2
  have haK : ∀ i, (![r0, r1, r2] i).head? = some (![a0, a1, a2] i) := by
    intro i; fin_cases i <;> simpa
  have hbK : ∀ i, (![r0, r1, r2] i).getLast? = some (![b0, b1, b2] i) := by
    intro i; fin_cases i <;> simpa
  have hFK : ∀ f ∈ ({q} : Set V), f ∉ S10.pverts ![r0, r1, r2] := by
    rintro f rfl ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · exact hqr0 hi
    · exact hq (hS1 f hi)
    · exact hq (hS2 f hi)
  have hmaj : ∀ f ∈ ({q} : Set V), ¬ S10.IsMajor G ![a0, a1, a2] ![b0, b1, b2] f := by
    rintro f rfl ⟨-, i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
  have hatt : ∀ x, x ∈ S10.attach G (S10.pverts ![r0, r1, r2]) {q} ↔
      x ∈ S10.pverts ![r0, r1, r2] ∧ G.Adj q x := by
    intro x; simp [S10.attach]
  have hA0 : a0 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) {q} :=
    (hatt a0).2 ⟨⟨0, by simpa using ha0m⟩, hqa0⟩
  have hB1 : b1 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) {q} :=
    (hatt b1).2 ⟨⟨1, by simpa using hb1m⟩, hqb1⟩
  have hloc : ¬ S10.IsLocal ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2]
      (S10.attach G (S10.pverts ![r0, r1, r2]) {q}) := by
    rintro (⟨i, hi⟩ | hA | hB)
    · fin_cases i
      · exact d01 b1 (by simpa using hi hB1) hb1m
      · exact d01 a0 ha0m (by simpa using hi hA0)
      · exact d02 a0 ha0m (by simpa using hi hA0)
    · obtain ⟨j, hj⟩ := hA hB1
      fin_cases j <;> simp at hj
      · exact hout0 a0 ha0m (hj ▸ hS1 b1 hb1m)
      · exact Set.disjoint_left.1 hAB ha1A (hj ▸ hb1B)
      · exact Set.disjoint_left.1 hAB ha2A (hj ▸ hb1B)
    · obtain ⟨j, hj⟩ := hB hA0
      fin_cases j <;> simp at hj
      · exact ban_ne hS hl0 hrs0 hj.symm
      · exact hout0 a0 ha0m (hj ▸ hS1 b1 hb1m)
      · exact hout0 a0 ha0m (hj ▸ hS2 b2 (List.mem_of_getLast? hb2))
  have h2 : ∃ y ∈ r2, G.Adj q y := by
    by_contra hno
    push Not at hno
    have hl : ∀ z ∈ S10.attach G (S10.pverts ![r0, r1, r2]) {q}, z ∉ ![r0, r1, r2] 2 := by
      intro z hz hz2
      simp at hz2
      exact hno z hz2 ((hatt z).1 hz).2
    obtain ⟨-, heq⟩ := SPGT.S10.lemma_10_4 G hG ![r0, r1, r2] ![a0, a1, a2] ![b0, b1, b2] hK haK
      hbK hnd {q} hFK (conn_single q) (fun _ => hmaj) hloc 2 hl
    have : b0 ∈ S10.attach G (S10.pverts ![r0, r1, r2]) {q} := by
      rw [heq]; exact ⟨0, by decide, Or.inr rfl⟩
    exact hqb0 ((hatt b0).1 this).2
  have hab1 : b1 ≠ a1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have := link_b hG hS hrs0 hP hPv hPb hPout hPint hqb0' hst ha1 hb1 ha2 hb2
    ⟨b1, hb1m, hab1, hqb1⟩ h2
  tauto
end n1
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S13CL
open StrongPerfectGraph
section fin1
variable {V : Type*} {G : SimpleGraph V}
theorem ip_snoc_inv {ys : List V} {b : V} (h : Main.IsInducedPath G (ys ++ [b])) {w : V}
    (hw : w ∈ ys) : G.Adj w b ↔ ys.getLast? = some w := by
  have hnd : ys.Nodup := (List.nodup_append.1 h.2.1).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have e1 : (ys ++ [b])[j]? = some ys[j] := by
    rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
  have e2 : (ys ++ [b])[ys.length]? = some b := by simp
  rw [ip_adj h e1 e2, last_idx hnd hj]
  omega
theorem interior_of {Q : List V} {x y w : V} (hx : Q.head? = some x) (hy : Q.getLast? = some y)
    (hw : w ∈ Q) (hwx : w ≠ x) (hwy : w ≠ y) : w ∈ SPGT.Interior Q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨i, ?_, ?_, List.getElem?_eq_getElem hi⟩
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hx
      exact absurd (Option.some_inj.1 hx) hwx
    · exact h
  · by_contra hc
    have : i = Q.length - 1 := by omega
    subst this
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi] at hy
    exact hwy (Option.some_inj.1 hy)
theorem no_tri {r : List V} (hip : Main.IsInducedPath G r) {x y z : V} (hx : x ∈ r) (hy : y ∈ r)
    (hz : z ∈ r) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hz
  have h1 := (ip_adj hip hi hj).1 hxy
  have h2 := (ip_adj hip hj hk).1 hyz
  have h3 := (ip_adj hip hi hk).1 hxz
  omega
theorem adj_len2 {r : List V} (hip : Main.IsInducedPath G r) (h2 : r.length = 2) {x y : V}
    (hx : r.head? = some x) (hy : r.getLast? = some y) : G.Adj x y := by
  rw [List.head?_eq_getElem?] at hx
  rw [List.getLast?_eq_getElem?, h2] at hy
  exact (ip_adj hip hx hy).2 (Or.inl rfl)
theorem gl_snoc (l : List V) (y : V) : (l ++ [y]).getLast? = some y := by simp
theorem gl_cons_app (x : V) (l : List V) (y : V) : (x :: (l ++ [y])).getLast? = some y :=
  gl_snoc (x :: l) y
theorem odd_succ_of {n : ℕ} (h : Odd (n - 1)) (h1 : 1 ≤ n) : Odd (n + 1) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
end fin1
section fin2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem M0_ip {b0 b2 : V}
    (hb0r : OddPrism.IsRightStar G A C B b0) (hb2B : b2 ∈ B)
    {L : List V} {q1 qn : V} (hL : Main.IsInducedPath Gᶜ L)
    (hq1 : L.head? = some q1) (hqn : L.getLast? = some qn)
    (hLS : ∀ x ∈ L, x ∉ A ∪ B ∪ C) (hLb0 : b0 ∉ L) (hq1b0 : ¬ G.Adj q1 b0)
    (hLb0' : ∀ x ∈ L, x ≠ q1 → G.Adj x b0)
    (hLb2 : ∀ x ∈ L, x ≠ qn → G.Adj x b2) (hqnb2 : ¬ G.Adj qn b2) :
    Main.IsInducedPath Gᶜ (b0 :: (L ++ [b2])) := by
  have hb2L : b2 ∉ L := fun h => hLS b2 h (Or.inl (Or.inr hb2B))
  have hb02 : b0 ≠ b2 := fun h => hb0r.1 (h ▸ Or.inl (Or.inr hb2B))
  have h1 : Main.IsInducedPath Gᶜ (L ++ [b2]) := by
    refine ip_snoc hL hb2L (fun x hx => ?_)
    rw [SimpleGraph.compl_adj, hqn, Option.some_inj]
    constructor
    · rintro ⟨-, hn⟩; by_contra h; exact hn (hLb2 x hx (Ne.symm h))
    · rintro rfl; exact ⟨fun h => hb2L (h ▸ hx), hqnb2⟩
  refine ip_cons h1 ?_ (fun x hx => ?_)
  · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]; exact ⟨hLb0, hb02⟩
  · rw [List.head?_append, hq1, Option.some_or, Option.some_inj, SimpleGraph.compl_adj]
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hxq : x = q1
      · subst hxq
        simp only [iff_true]
        exact ⟨fun h => hLb0 (h ▸ hx), fun h => hq1b0 h.symm⟩
      · have := hLb0' x hx hxq
        constructor
        · rintro ⟨-, h⟩; exact absurd this.symm h
        · intro h; exact absurd h.symm hxq
    · simp only [List.mem_singleton] at hx; subst hx
      constructor
      · rintro ⟨-, h⟩; exact absurd (hb0r.2.1 _ hb2B) h
      · intro h; exact absurd (h ▸ List.mem_of_mem_head? hq1) hb2L
theorem Pp_ip (hS : OddPrism.IsStepConnected G A C B) {a0 : V}
    (ha0l : OddPrism.IsLeftStar G A C B a0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) :
    Main.IsInducedPath G (a0 :: (r2 ++ [b1])) := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hb1m : b1 ∈ r1 := List.mem_of_getLast? hb1
  have hab1 : b1 ≠ a1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have hb1r2 : b1 ∉ r2 := hst.2.2.1 b1 hb1m
  have h1 : Main.IsInducedPath G (r2 ++ [b1]) := by
    refine ip_snoc hip2 hb1r2 (fun x hx => ?_)
    rw [G.adj_comm, step_adj hS hst ha1 hb1 ha2 hb2 hb1m hx, hb2, Option.some_inj]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hab1
      · exact h.symm
    · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
  refine ip_cons h1 ?_ (fun x hx => ?_)
  · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨fun h => ha0l.1 ((rung_mem hS hst.2.1 ha2 hb2 h).2.2),
      fun h => ha0l.1 (h ▸ Or.inl (Or.inr hb1B))⟩
  · rw [List.head?_append, ha2, Option.some_or, Option.some_inj]
    rcases List.mem_append.1 hx with hx | hx
    · rw [lstar_rung_adj hS ha0l hst.2.1 ha2 hb2 hx, eq_comm]
    · simp only [List.mem_singleton] at hx; subst hx
      constructor
      · intro h; exact absurd h (ha0l.2.2 _ (Or.inl hb1B))
      · intro h; exact absurd (h ▸ List.mem_of_mem_head? ha2) hb1r2
theorem n_odd (hG : Main.IsBerge G) {b0 b2 z : V} {L : List V}
    (hM : Main.IsInducedPath Gᶜ (b0 :: (L ++ [b2])))
    (hb0L : b0 ∉ L) (hb2L : b2 ∉ L) (hb02 : b0 ≠ b2)
    (hzL : z ∉ L) (hz0 : z ≠ b0) (hz2 : z ≠ b2) (hzb0 : ¬ G.Adj z b0) (hzb2 : ¬ G.Adj z b2)
    (hzL' : ∀ x ∈ L, G.Adj z x) (hL1 : 1 ≤ L.length) : Odd L.length := by
  have h3 : 3 ≤ (b0 :: (L ++ [b2])).length := by simp; omega
  have hzM : z ∉ b0 :: (L ++ [b2]) := by
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, not_or]
    exact ⟨hz0, hzL, hz2⟩
  have hadj : ∀ w ∈ b0 :: (L ++ [b2]), (Gᶜ.Adj z w ↔ w = b0 ∨ w = b2) := by
    intro w hw
    rw [SimpleGraph.compl_adj]
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact iff_of_true ⟨hz0, hzb0⟩ (Or.inl rfl)
    · exact iff_of_false (fun h => h.2 (hzL' w hw))
        (by rintro (rfl | rfl); exact hb0L hw; exact hb2L hw)
    · exact iff_of_true ⟨hz2, hzb2⟩ (Or.inr rfl)
  have := list_apex (berge_compl hG) hM h3 rfl (gl_cons_app b0 L b2) hzM hadj
  obtain ⟨k, hk⟩ := this
  have hlen : (b0 :: (L ++ [b2])).length = L.length + 2 := by simp
  rw [hlen] at hk
  exact ⟨k - 1, by omega⟩
theorem case_H (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B)
    {a0 b0 : V} (ha0l : OddPrism.IsLeftStar G A C B a0)
    (hb0r : OddPrism.IsRightStar G A C B b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    {L : List V} {q1 qn : V} (hL : Main.IsInducedPath Gᶜ L) (hL1 : 1 ≤ L.length)
    (hq1 : L.head? = some q1) (hqn : L.getLast? = some qn)
    (hLS : ∀ x ∈ L, x ∉ A ∪ B ∪ C) (hLb0 : b0 ∉ L) (hq1b0 : ¬ G.Adj q1 b0)
    (hLb0' : ∀ x ∈ L, x ≠ q1 → G.Adj x b0)
    (hLb2 : ∀ x ∈ L, x ≠ qn → G.Adj x b2) (hqnb2 : ¬ G.Adj qn b2)
    (ha0L : ∀ x ∈ L, G.Adj a0 x) (hb1L : ∀ x ∈ L, G.Adj b1 x)
    (hbal : Main.IsBalanced G (A ∪ B ∪ C) (insert b0 {x | x ∈ L}))
    (ha0b0 : G.Adj a0 b0) (ha2b2 : G.Adj a2 b2) (ha2L : ∀ x ∈ L, G.Adj a2 x) : False := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hb1m : b1 ∈ r1 := List.mem_of_getLast? hb1
  have ha2m : a2 ∈ r2 := List.mem_of_mem_head? ha2
  have hb2m : b2 ∈ r2 := List.mem_of_getLast? hb2
  have hab1 : b1 ≠ a1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have hM0 := M0_ip hb0r hb2B hL hq1 hqn hLS hLb0 hq1b0 hLb0' hLb2 hqnb2
  have hSa2 : a2 ∈ A ∪ B ∪ C := Or.inl (Or.inl ha2A)
  have hSb2 : b2 ∈ A ∪ B ∪ C := Or.inl (Or.inr hb2B)
  have hSb1 : b1 ∈ A ∪ B ∪ C := Or.inl (Or.inr hb1B)
  have hb2L : b2 ∉ L := fun h => hLS b2 h hSb2
  have ha2L' : a2 ∉ L := fun h => hLS a2 h hSa2
  have hb1L' : b1 ∉ L := fun h => hLS b1 h hSb1
  have ha0L' : a0 ∉ L := fun h => G.loopless.irrefl a0 (ha0L a0 h)
  have hb0S : b0 ∉ A ∪ B ∪ C := hb0r.1
  have ha0S : a0 ∉ A ∪ B ∪ C := ha0l.1
  have ha2b0 : a2 ≠ b0 := fun h => hb0S (h ▸ hSa2)
  have hb2b0 : b2 ≠ b0 := fun h => hb0S (h ▸ hSb2)
  have ha2b2' : a2 ≠ b2 := ha2b2.ne
  have ha0a2 : a0 ≠ a2 := fun h => ha0S (h ▸ hSa2)
  have ha0b2 : a0 ≠ b2 := fun h => ha0S (h ▸ hSb2)
  have ha0b0' : a0 ≠ b0 := ha0b0.ne
  have hb1a2 : b1 ≠ a2 := fun h => hst.2.2.1 b1 hb1m (h ▸ ha2m)
  have hb1b2 : b1 ≠ b2 := fun h => hst.2.2.1 b1 hb1m (h ▸ hb2m)
  have hb1b0 : b1 ≠ b0 := fun h => hb0S (h ▸ hSb1)
  have hb1a0 : b1 ≠ a0 := fun h => ha0S (h ▸ hSb1)
  have hb0a2adj : ¬ G.Adj b0 a2 := by
    rw [rstar_rung_adj hS hb0r hst.2.1 ha2 hb2 ha2m]; exact ha2b2'
  have hb1a2adj : ¬ G.Adj b1 a2 := by
    rw [step_adj hS hst ha1 hb1 ha2 hb2 hb1m ha2m]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hab1 h
    · exact ha2b2' h
  have hb1b2adj : G.Adj b1 b2 := (step_adj hS hst ha1 hb1 ha2 hb2 hb1m hb2m).2 (Or.inr ⟨rfl, rfl⟩)
  have hL2 : Main.IsInducedPath Gᶜ (a2 :: (b0 :: (L ++ [b2]))) := by
    refine ip_cons hM0 ?_ (fun x hx => ?_)
    · simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, not_or]
      exact ⟨ha2b0, ha2L', ha2b2'⟩
    · simp only [List.head?_cons, Option.some_inj, SimpleGraph.compl_adj]
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact iff_of_true ⟨ha2b0, fun h => hb0a2adj h.symm⟩ rfl
      · exact iff_of_false (fun h => h.2 (ha2L x hx)) (fun h => hLb0 (h ▸ hx))
      · exact iff_of_false (fun h => h.2 ha2b2) (fun h => hb2b0 h.symm)
  have hM1 : Main.IsInducedPath Gᶜ ((a2 :: (b0 :: (L ++ [b2]))) ++ [a0]) := by
    refine ip_snoc hL2 ?_ (fun x hx => ?_)
    · simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, not_or]
      exact ⟨ha0a2, ha0b0', ha0L', ha0b2⟩
    · have hgl : (a2 :: b0 :: (L ++ [b2])).getLast? = some b2 := gl_snoc (a2 :: b0 :: L) b2
      rw [SimpleGraph.compl_adj, hgl, Option.some_inj]
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | hx | rfl
      · exact iff_of_false (fun h => h.2 (ha0l.2.1 _ ha2A).symm) ha2b2'.symm
      · exact iff_of_false (fun h => h.2 ha0b0.symm) hb2b0
      · exact iff_of_false (fun h => h.2 (ha0L x hx).symm) (fun h => hb2L (h ▸ hx))
      · exact iff_of_true ⟨ha0b2.symm, fun h => ha0l.2.2 _ (Or.inl hb2B) h.symm⟩ rfl
  have hb1M : b1 ∉ (a2 :: (b0 :: (L ++ [b2]))) ++ [a0] := by
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, not_or]
    exact ⟨⟨hb1a2, hb1b0, hb1L', hb1b2⟩, hb1a0⟩
  have hadj : ∀ w ∈ (a2 :: (b0 :: (L ++ [b2]))) ++ [a0], (Gᶜ.Adj b1 w ↔ w = a2 ∨ w = a0) := by
    intro w hw
    rw [SimpleGraph.compl_adj]
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
    rcases hw with (rfl | rfl | hw | rfl) | rfl
    · exact iff_of_true ⟨hb1a2, hb1a2adj⟩ (Or.inl rfl)
    · exact iff_of_false (fun h => h.2 (hb0r.2.1 _ hb1B).symm)
        (by rintro (h | h); exact ha2b0 h.symm; exact ha0b0' h.symm)
    · exact iff_of_false (fun h => h.2 (hb1L w hw))
        (by rintro (rfl | rfl); exact ha2L' hw; exact ha0L' hw)
    · exact iff_of_false (fun h => h.2 hb1b2adj)
        (by rintro (h | h); exact ha2b2' h.symm; exact ha0b2 h.symm)
    · exact iff_of_true ⟨hb1a0, fun h => ha0l.2.2 _ (Or.inl hb1B) h.symm⟩ (Or.inr rfl)
  have hev := list_apex (berge_compl hG) hM1 (by simp) rfl (gl_snoc _ _) hb1M hadj
  have hodd : Odd L.length := by
    obtain ⟨k, hk⟩ := hev
    have hlen : ((a2 :: (b0 :: (L ++ [b2]))) ++ [a0]).length = L.length + 4 := by simp
    rw [hlen] at hk
    exact ⟨k - 2, by omega⟩
  refine hbal.2 _ a2 b2 hL2 ?_ rfl (gl_snoc (a2 :: b0 :: L) b2) hSa2 hSb2 ha2b2 ?_
  · obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by simp; omega⟩
  · intro w hw hw1 hw2
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hw
    rcases hw with h | h | h | h
    · exact absurd h hw1
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hw2
end fin2
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section fin3
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem case_leap (hS : OddPrism.IsStepConnected G A C B) {a0 : V}
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2) (hodd2 : Odd (r2.length - 1))
    {Y : Set V} (hbal : Main.IsBalanced G (A ∪ B ∪ C) Y) {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y)
    (haS : a ∉ A ∪ B ∪ C) (hbS : b ∉ A ∪ B ∪ C)
    (h6 : 6 ≤ (a0 :: (r2 ++ [b1])).length) (hleap : SPGT.IsLeap G (a0 :: (r2 ++ [b1])) a b) :
    False := by
  obtain ⟨hnab, hA', hB'⟩ := hleap
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hlen : (a0 :: (r2 ++ [b1])).length = r2.length + 2 := by simp
  have hidx : ∀ j v, r2[j]? = some v → (a0 :: (r2 ++ [b1]))[j+1]? = some v := by
    intro j v h
    rw [List.getElem?_cons_succ, List.getElem?_append_left (lt_of_get h)]; exact h
  have hnd2 := hip2.2.1
  have haadj : ∀ v ∈ r2, G.Adj a v ↔ r2.head? = some v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [hA' (j+1) _ (hidx j _ (List.getElem?_eq_getElem hj)), hlen, head_idx hnd2 hj]
    omega
  have hbadj : ∀ v ∈ r2, G.Adj b v ↔ r2.getLast? = some v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [hB' (j+1) _ (hidx j _ (List.getElem?_eq_getElem hj)), hlen, last_idx hnd2 hj]
    omega
  have hbr2 : b ∉ r2 := fun h => hbS (hS2 b h)
  have har2 : a ∉ r2 := fun h => haS (hS2 a h)
  have ha2m := List.mem_of_mem_head? ha2
  have hab : a ≠ b := by
    intro h
    have e1 := (haadj a2 ha2m).2 ha2
    rw [h] at e1
    have e2 := (hbadj a2 ha2m).1 e1
    rw [hb2, Option.some_inj] at e2
    exact Set.disjoint_left.1 hS.1.1 ha2A (e2 ▸ hb2B)
  have hT1 : Main.IsInducedPath G (r2 ++ [b]) := by
    refine ip_snoc hip2 hbr2 (fun x hx => ?_)
    rw [G.adj_comm]; exact hbadj x hx
  have hT : Main.IsInducedPath G (a :: (r2 ++ [b])) := by
    refine ip_cons hT1 ?_ (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨har2, hab⟩
    · rw [List.head?_append, ha2, Option.some_or]
      rcases List.mem_append.1 hx with hx | hx
      · rw [haadj x hx, ha2]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; subst hx
        exact iff_of_false hnab (fun h => hbr2 (Option.some_inj.1 h ▸ ha2m))
  refine hbal.1 _ a b hT ?_ rfl (gl_cons_app _ _ _) haY hbY hnab ?_
  · have : (a :: (r2 ++ [b])).length - 1 = r2.length + 1 := by simp
    rw [this]; exact odd_succ_of hodd2 (List.length_pos_of_mem ha2m)
  · intro x hx hxa hxb
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
    rcases hx with h | h | h
    · exact absurd h hxa
    · exact hS2 x h
    · exact absurd h hxb
theorem case_c (hS : OddPrism.IsStepConnected G A C B) {a0 : V}
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a2 b2 b1 : V}
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    {L : List V} {Y : Set V} (hbal : Main.IsBalanced G (A ∪ B ∪ C) Y) (hLY : ∀ x ∈ L, x ∈ Y)
    (hP' : Main.IsInducedPath G (a0 :: (r2 ++ [b1])))
    (h4 : (a0 :: (r2 ++ [b1])).length = 4) {Q : List V} {x y : V}
    (hx : (a0 :: (r2 ++ [b1]))[1]? = some x) (hy : (a0 :: (r2 ++ [b1]))[2]? = some y)
    (hQ : SPGT.IsPathVia Gᶜ Q x y {z | z ∈ L}) (hQo : Odd (Q.length - 1)) : False := by
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hl : r2.length = 2 := by simp at h4; omega
  have hxy : G.Adj x y := (ip_adj hP' hx hy).2 (Or.inl rfl)
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hx hy
  exact hbal.2 Q x y hQ.1 hQo hQ.2.1 hQ.2.2.1 (hS2 x (mem_of_get hx)) (hS2 y (mem_of_get hy)) hxy
    (fun w hw hwx hwy => hLY w (hQ.2.2.2 (interior_of hQ.2.1 hQ.2.2.1 hw hwx hwy)))
end fin3
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section fin4
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem case_i (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B)
    {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (hodd0 : Odd (r0.length - 1)) (hodd2 : Odd (r2.length - 1))
    {L : List V} {q1 qn : V} (hL : Main.IsInducedPath Gᶜ L) (hL2 : 2 ≤ L.length)
    (hq1 : L.head? = some q1) (hqn : L.getLast? = some qn)
    (hLS : ∀ x ∈ L, x ∉ A ∪ B ∪ C) (hLb0 : b0 ∉ L) (hq1b0 : ¬ G.Adj q1 b0)
    (hLb0' : ∀ x ∈ L, x ≠ q1 → G.Adj x b0)
    (hLb2 : ∀ x ∈ L, x ≠ qn → G.Adj x b2) (hqnb2 : ¬ G.Adj qn b2)
    (hb1L : ∀ x ∈ L, G.Adj b1 x)
    {u w : V} (hu : u = a0 ∨ (u ∈ r2 ∧ u ≠ b2)) (hw : w = a0 ∨ (w ∈ r2 ∧ w ≠ b2))
    (huw : G.Adj u w) (huL : ∀ x ∈ L, G.Adj u x) (hwL : ∀ x ∈ L, G.Adj w x)
    (hgood : (¬ G.Adj u b0 ∧ ¬ G.Adj u b2) ∨ (¬ G.Adj w b0 ∧ ¬ G.Adj w b2)) : False := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hb1m : b1 ∈ r1 := List.mem_of_getLast? hb1
  have hb2m : b2 ∈ r2 := List.mem_of_getLast? hb2
  have ha2m : a2 ∈ r2 := List.mem_of_mem_head? ha2
  have hab1 : b1 ≠ a1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have hab0 : a0 ≠ b0 := ban_ne hS hl0 hrs0
  have hSb2 : b2 ∈ A ∪ B ∪ C := Or.inl (Or.inr hb2B)
  have hb2L : b2 ∉ L := fun h => hLS b2 h hSb2
  have hb02 : b0 ≠ b2 := fun h => hrs0.1 (h ▸ hSb2)
  have hM0 := M0_ip hrs0 hb2B hL hq1 hqn hLS hLb0 hq1b0 hLb0' hLb2 hqnb2
  have zfacts : ∀ z, (z = a0 ∨ (z ∈ r2 ∧ z ≠ b2)) → (∀ x ∈ L, G.Adj z x) →
      z ∉ L ∧ z ≠ b0 ∧ z ≠ b2 := by
    intro z hz hzL
    refine ⟨fun h => G.loopless.irrefl z (hzL z h), ?_, ?_⟩
    · rcases hz with rfl | ⟨hz, -⟩
      · exact hab0
      · exact fun h => hrs0.1 (h ▸ hS2 z hz)
    · rcases hz with rfl | ⟨-, hz⟩
      · exact fun h => hl0.1 (h ▸ hSb2)
      · exact hz
  have hodd : Odd L.length := by
    rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e1, e2, e3⟩ := zfacts u hu huL
      exact n_odd hG hM0 hLb0 hb2L hb02 e1 e2 e3 h1 h2 huL (by omega)
    · obtain ⟨e1, e2, e3⟩ := zfacts w hw hwL
      exact n_odd hG hM0 hLb0 hb2L hb02 e1 e2 e3 h1 h2 hwL (by omega)
  have hL3 : 3 ≤ L.length := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hb0
  have hip0' : Main.IsInducedPath G (ys ++ [b0]) := hys ▸ hip0
  have hr0nd := hip0'.2.1
  have hb0ys : b0 ∉ ys := fun h => (List.nodup_append.1 hr0nd).2.2 b0 h b0 (by simp) rfl
  have hysr0 : ∀ y ∈ ys, y ∈ r0 := fun y hy => hys ▸ List.mem_append_left _ hy
  have hys0 : ys.head? = some a0 := by
    rw [hys] at ha0
    rcases ys with _ | ⟨y, ys'⟩
    · simp at ha0; exact absurd ha0.symm hab0
    · simpa using ha0
  have hysne : ys ≠ [] := by rintro rfl; simp at hys0
  have hysip : Main.IsInducedPath G ys := by
    have := ip_take hip0' (n := ys.length) (List.length_pos_iff.2 hysne)
    simpa using this
  obtain ⟨y0, hy0⟩ : ∃ y0, ys.getLast? = some y0 := ⟨_, List.getLast?_eq_getLast hysne⟩
  have hysS : ∀ y ∈ ys, y ∉ A ∪ B ∪ C := fun y hy => hout0 y (hysr0 y hy)
  have hM : Main.IsInducedPath G (r2.reverse ++ ys) := by
    refine ip_append (ip_rev hip2) hysip ?_ ?_
    · intro x hx hx'; exact hysS x hx' (hS2 x (List.mem_reverse.1 hx))
    · intro x hx y hy
      rw [List.mem_reverse] at hx
      have hyb0 : y ≠ b0 := fun h => hb0ys (h ▸ hy)
      rw [List.getLast?_reverse, ha2, hys0, Option.some_inj, Option.some_inj, G.adj_comm,
        ban_rung_adj hS hr0 ha0 hb0 hst.2.1 ha2 hb2 (hysr0 y hy) hx]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        · exact ⟨h2.symm, h1.symm⟩
        · exact absurd h1 hyb0
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2.symm, h1.symm⟩
  have hMh : (r2.reverse ++ ys).head? = some b2 := by
    rw [List.head?_append, List.head?_reverse, hb2, Option.some_or]
  have hMl : (r2.reverse ++ ys).getLast? = some y0 := by
    rw [List.getLast?_append, hy0, Option.some_or]
  have hy0ys : y0 ∈ ys := List.mem_of_getLast? hy0
  have hC : Main.IsHole G (b0 :: (r2.reverse ++ ys)) := by
    refine hole_of_apex hM ?_ ?_ ?_
    · simp only [List.length_append, List.length_reverse]
      have := List.length_pos_of_mem hb2m
      have : 2 ≤ r2.length := two_le_of_ne ha2 hb2
        (fun h => Set.disjoint_left.1 hAB ha2A (h ▸ hb2B))
      have := List.length_pos_iff.2 hysne
      omega
    · simp only [List.mem_append, List.mem_reverse, not_or]
      exact ⟨fun h => hrs0.1 (hS2 b0 h), hb0ys⟩
    · intro x hx
      rw [hMh, hMl, Option.some_inj, Option.some_inj]
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.mem_reverse] at hx
        rw [rstar_rung_adj hS hrs0 hst.2.1 ha2 hb2 hx]
        constructor
        · intro h; exact Or.inl h.symm
        · rintro (h | h)
          · exact h.symm
          · exact absurd (hS2 x hx) (h ▸ hysS y0 hy0ys)
      · rw [G.adj_comm, ip_snoc_inv hip0' hx, hy0, Option.some_inj]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact absurd (h ▸ hSb2) (hysS x hx)
          · exact h
  have hp1 : (b0 :: (r2.reverse ++ ys))[0]? = some b0 := rfl
  have hp2 : (b0 :: (r2.reverse ++ ys))[1]? = some b2 := by
    rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]; exact hMh
  have h6 : 6 ≤ (b0 :: (r2.reverse ++ ys)).length := by
    have hl0 : r0.length = ys.length + 1 := by rw [hys]; simp
    have h2 : 2 ≤ r2.length := two_le_of_ne ha2 hb2
      (fun h => Set.disjoint_left.1 hAB ha2A (h ▸ hb2B))
    have hys1 := List.length_pos_iff.2 hysne
    simp only [List.length_cons, List.length_append, List.length_reverse]
    by_contra hlt
    obtain ⟨k0, hk0⟩ := hodd0
    obtain ⟨k2, hk2⟩ := hodd2
    have hlen2 : r2.length = 2 := by omega
    have hlen0 : r0.length = 2 := by omega
    have e1 : G.Adj a0 b0 := adj_len2 hip0 hlen0 ha0 hb0
    have e2 : ∀ z ∈ r2, z ≠ b2 → G.Adj z b2 := by
      intro z hz hzb
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz
      have hjl := lt_of_get hj
      have hb2' : r2[1]? = some b2 := by
        rw [List.getLast?_eq_getElem?, hlen2] at hb2; exact hb2
      have hj0 : j = 0 := by
        by_contra hne
        have : j = 1 := by omega
        subst this
        rw [hb2'] at hj
        exact hzb (Option.some_inj.1 hj).symm
      subst hj0
      exact (ip_adj hip2 hj hb2').2 (Or.inl rfl)
    have hz : ∀ z, (z = a0 ∨ (z ∈ r2 ∧ z ≠ b2)) → G.Adj z b0 ∨ G.Adj z b2 := by
      rintro z (rfl | ⟨hz, hzb⟩)
      · exact Or.inl e1
      · exact Or.inr (e2 z hz hzb)
    rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hz u hu with h | h
      · exact h1 h
      · exact h2 h
    · rcases hz w hw with h | h
      · exact h1 h
      · exact h2 h
  have hz33 : ∀ v ∈ b0 :: (L ++ [b2]), G.Adj b1 v := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact (hrs0.2.1 b1 hb1B).symm
    · exact hb1L v hv
    · exact (step_adj hS hst ha1 hb1 ha2 hb2 hb1m hb2m).2 (Or.inr ⟨rfl, rfl⟩)
  have hCnd := hC.2.1
  have hzC : ∀ i v, 2 ≤ i → (b0 :: (r2.reverse ++ ys))[i]? = some v → ¬ G.Adj b1 v := by
    intro i v hi hv
    have hv0 : v ≠ b0 := by
      rintro rfl; have := nd_idx hCnd hv hp1; omega
    have hv2 : v ≠ b2 := by
      rintro rfl; have := nd_idx hCnd hv hp2; omega
    have hvM : v ∈ r2.reverse ++ ys := by
      rcases List.mem_cons.1 (mem_of_get hv) with h | h
      · exact absurd h hv0
      · exact h
    rcases List.mem_append.1 hvM with h | h
    · rw [List.mem_reverse] at h
      rw [step_adj hS hst ha1 hb1 ha2 hb2 hb1m h]
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact hab1 h1
      · exact hv2 h2
    · intro hadj
      rcases (ban_rung_adj hS hr0 ha0 hb0 hst.1 ha1 hb1 (hysr0 v h) hb1m).1 hadj.symm with
        ⟨-, h1⟩ | ⟨h1, -⟩
      · exact hab1 h1
      · exact hv0 h1
  have h33 := SPGT.Tools.lemma_3_3 G hG (b0 :: (r2.reverse ++ ys)) L hC h6 b0 b2 hp1 hp2 hM0
    hodd hL3 b1 hz33 hzC
  dsimp only at h33
  obtain ⟨hsub, -⟩ := h33
  have memS : ∀ z, (z = a0 ∨ (z ∈ r2 ∧ z ≠ b2)) → (∀ x ∈ L, G.Adj z x) →
      (∃ i, 2 ≤ i ∧ (b0 :: (r2.reverse ++ ys))[i]? = some z) ∧
      ((∀ q ∈ L.dropLast, G.Adj z q) ∨ (∀ q ∈ L.tail, G.Adj z q)) := by
    intro z hz hzL
    obtain ⟨-, hz0, hz2⟩ := zfacts z hz hzL
    refine ⟨?_, Or.inl (fun q hq => hzL q (List.mem_of_mem_dropLast hq))⟩
    have hzM : z ∈ r2.reverse ++ ys := by
      rcases hz with rfl | ⟨hz, -⟩
      · exact List.mem_append_right _ (List.mem_of_mem_head? hys0)
      · exact List.mem_append_left _ (List.mem_reverse.2 hz)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_cons_of_mem b0 hzM)
    refine ⟨i, ?_, hi⟩
    rcases i with _ | _ | i
    · rw [hp1] at hi; exact absurd (Option.some_inj.1 hi).symm hz0
    · rw [hp2] at hi; exact absurd (Option.some_inj.1 hi).symm hz2
    · omega
  exact huw.ne (hsub (memS u hu huL) (memS w hw hwL))
end fin4
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
section fin5
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
theorem fin114 (hG : Main.IsBerge G) (hS : OddPrism.IsStepConnected G A C B)
    {r0 : List V} (hr0 : OddPrism.IsBanister G A C B r0) {a0 b0 : V}
    (ha0 : r0.head? = some a0) (hb0 : r0.getLast? = some b0)
    {r1 r2 : List V} (hst : OddPrism.IsStep G A C B r1 r2) {a1 b1 a2 b2 : V}
    (ha1 : r1.head? = some a1) (hb1 : r1.getLast? = some b1)
    (ha2 : r2.head? = some a2) (hb2 : r2.getLast? = some b2)
    (hodd0 : Odd (r0.length - 1)) (hodd2 : Odd (r2.length - 1))
    {L : List V} {q1 qn : V} (hL : Main.IsInducedPath Gᶜ L) (hL2 : 2 ≤ L.length)
    (hq1 : L.head? = some q1) (hqn : L.getLast? = some qn)
    (hLS : ∀ x ∈ L, x ∉ A ∪ B ∪ C) (hLb0 : b0 ∉ L) (hq1b0 : ¬ G.Adj q1 b0)
    (hLb0' : ∀ x ∈ L, x ≠ q1 → G.Adj x b0)
    (hLb2 : ∀ x ∈ L, x ≠ qn → G.Adj x b2) (hqnb2 : ¬ G.Adj qn b2)
    (ha0L : ∀ x ∈ L, G.Adj a0 x) (hb1L : ∀ x ∈ L, G.Adj b1 x)
    (hbal : Main.IsBalanced G (A ∪ B ∪ C) (insert b0 {x | x ∈ L})) : False := by
  obtain ⟨hAB, -⟩ := hS.1
  obtain ⟨hip0, hout0, hl0, hrs0, hint0⟩ := ban_facts hr0 ha0 hb0
  obtain ⟨hip1, ha1A, hb1B, -⟩ := rung_cls hst.1 ha1 hb1
  obtain ⟨hip2, ha2A, hb2B, -⟩ := rung_cls hst.2.1 ha2 hb2
  have hS2 : ∀ x ∈ r2, x ∈ A ∪ B ∪ C := fun x hx => (rung_mem hS hst.2.1 ha2 hb2 hx).2.2
  have hb1m : b1 ∈ r1 := List.mem_of_getLast? hb1
  have hb2m : b2 ∈ r2 := List.mem_of_getLast? hb2
  have ha2m : a2 ∈ r2 := List.mem_of_mem_head? ha2
  have hab1 : b1 ≠ a1 := fun h => Set.disjoint_left.1 hAB ha1A (h ▸ hb1B)
  have hP' := Pp_ip hS hl0 hst ha1 hb1 ha2 hb2
  have hX : Main.IsConnectedSet Gᶜ {x | x ∈ L} := conn_of_ip hL
  have hPX : ∀ v ∈ a0 :: (r2 ++ [b1]), v ∉ {x | x ∈ L} := by
    intro v hv hvL
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact G.loopless.irrefl v (ha0L v hvL)
    · exact hLS v hvL (hS2 v hv)
    · exact hLS v hvL (Or.inl (Or.inr hb1B))
  have hoddP : Odd ((a0 :: (r2 ++ [b1])).length - 1) := by
    have : (a0 :: (r2 ++ [b1])).length - 1 = r2.length + 1 := by simp
    rw [this]; exact odd_succ_of hodd2 (List.length_pos_of_mem ha2m)
  have hqnm : qn ∈ L := List.mem_of_getLast? hqn
  have hLY : ∀ x ∈ L, x ∈ insert b0 {x | x ∈ L} := fun x hx => Or.inr hx
  rcases SPGT.Tools.lemma_2_1 G hG {x | x ∈ L} hX _ hP' hPX hoddP a0 b1 rfl (gl_cons_app _ _ _)
      (fun x hx => ha0L x hx) (fun x hx => hb1L x hx) with
    ⟨i, u, w, hu, hw, huX, hwX⟩ | ⟨h6, a, ha, b, hb, hleap⟩ | ⟨h4, Q, x, y, hx, hy, hQ, hQo⟩
  · have huw : G.Adj u w := (ip_adj hP' hu hw).2 (Or.inl rfl)
    have hum := mem_of_get hu
    have hwm := mem_of_get hw
    have hub2 : u ≠ b2 := by rintro rfl; exact hqnb2 (huX qn hqnm).symm
    have hwb2 : w ≠ b2 := by rintro rfl; exact hqnb2 (hwX qn hqnm).symm
    have cls : ∀ z z', z ∈ a0 :: (r2 ++ [b1]) → z' ∈ a0 :: (r2 ++ [b1]) → G.Adj z z' →
        z ≠ b2 → z' ≠ b2 → (z = a0 ∨ (z ∈ r2 ∧ z ≠ b2)) := by
      intro z z' hz hz' hzz' hzb hz'b
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hz hz'
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr ⟨hz, hzb⟩
      · exfalso
        subst hz
        rcases hz' with hz' | hz' | hz'
        · subst hz'; exact hl0.2.2 _ (Or.inl hb1B) hzz'.symm
        · rcases (step_adj hS hst ha1 hb1 ha2 hb2 hb1m hz').1 hzz' with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact hab1 h1
          · exact hz'b h2
        · subst hz'; exact hzz'.ne rfl
    have hu' := cls u w hum hwm huw hub2 hwb2
    have hw' := cls w u hwm hum huw.symm hwb2 hub2
    by_cases hg : (¬ G.Adj u b0 ∧ ¬ G.Adj u b2) ∨ (¬ G.Adj w b0 ∧ ¬ G.Adj w b2)
    · exact case_i hG hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2 hodd0 hodd2 hL hL2 hq1 hqn hLS hLb0
        hq1b0 hLb0' hLb2 hqnb2 hb1L hu' hw' huw (fun x hx => huX x hx) (fun x hx => hwX x hx) hg
    · have bad : ∀ z, (z = a0 ∨ (z ∈ r2 ∧ z ≠ b2)) → ¬ (¬ G.Adj z b0 ∧ ¬ G.Adj z b2) →
          (z = a0 ∧ G.Adj a0 b0) ∨ (z ∈ r2 ∧ G.Adj z b2) := by
        rintro z (hz | ⟨hz, hzb⟩) hn
        · subst hz
          refine Or.inl ⟨rfl, ?_⟩
          by_contra h; exact hn ⟨h, hl0.2.2 b2 (Or.inl hb2B)⟩
        · refine Or.inr ⟨hz, ?_⟩
          by_contra h
          exact hn ⟨fun h' => hzb ((rstar_rung_adj hS hrs0 hst.2.1 ha2 hb2 hz).1 h'.symm), h⟩
      have hL1 : 1 ≤ L.length := by omega
      rcases bad u hu' (fun h => hg (Or.inl h)) with ⟨hua, e1⟩ | ⟨hur, e1⟩ <;>
        rcases bad w hw' (fun h => hg (Or.inr h)) with ⟨hwa, e2⟩ | ⟨hwr, e2⟩
      · exact huw.ne (hua.trans hwa.symm)
      · have hw2 : w = a2 := (lstar_rung_adj hS hl0 hst.2.1 ha2 hb2 hwr).1 (hua ▸ huw)
        subst hw2
        exact case_H hG hS hl0 hrs0 hst ha1 hb1 ha2 hb2 hL hL1 hq1 hqn hLS hLb0 hq1b0 hLb0'
          hLb2 hqnb2 ha0L hb1L hbal e1 e2 (fun x hx => hwX x hx)
      · have hu2 : u = a2 := (lstar_rung_adj hS hl0 hst.2.1 ha2 hb2 hur).1 (hwa ▸ huw.symm)
        subst hu2
        exact case_H hG hS hl0 hrs0 hst ha1 hb1 ha2 hb2 hL hL1 hq1 hqn hLS hLb0 hq1b0 hLb0'
          hLb2 hqnb2 ha0L hb1L hbal e2 e1 (fun x hx => huX x hx)
      · exact no_tri hip2 hur hwr hb2m huw e2 e1
  · exact case_leap (a1 := a1) hS hst ha2 hb2 hodd2 hbal (Or.inr ha) (Or.inr hb) (hLS a ha)
      (hLS b hb) h6 hleap
  · exact case_c hS hst ha2 hb2 hbal hLY hP' h4 hx hy hQ hQo
theorem min_antipath {Q : Set V} {b0 : V} (hb0B : ∀ b ∈ B, G.Adj b0 b)
    (hex : ∃ L : List V, Main.IsInducedPath Gᶜ L ∧ (∀ x ∈ L, x ∈ Q) ∧
      (∃ x, L.head? = some x ∧ x ≠ b0 ∧ ¬ G.Adj x b0) ∧
      (∃ y, L.getLast? = some y ∧ ∃ b ∈ B, ¬ G.Adj y b)) :
    ∃ L : List V, ∃ q1 qn, Main.IsInducedPath Gᶜ L ∧ (∀ x ∈ L, x ∈ Q) ∧
      L.head? = some q1 ∧ L.getLast? = some qn ∧
      q1 ≠ b0 ∧ ¬ G.Adj q1 b0 ∧ (∃ b ∈ B, ¬ G.Adj qn b) ∧
      (∀ x ∈ L, x ≠ q1 → x ≠ b0 ∧ G.Adj x b0) ∧ (∀ x ∈ L, x ≠ qn → ∀ b ∈ B, G.Adj x b) := by
  classical
  have hex' : ∃ n, ∃ L : List V, L.length = n ∧ (Main.IsInducedPath Gᶜ L ∧ (∀ x ∈ L, x ∈ Q) ∧
      (∃ x, L.head? = some x ∧ x ≠ b0 ∧ ¬ G.Adj x b0) ∧
      (∃ y, L.getLast? = some y ∧ ∃ b ∈ B, ¬ G.Adj y b)) := by
    obtain ⟨L, hL⟩ := hex; exact ⟨L.length, L, rfl, hL⟩
  obtain ⟨L, hlen, hip, hQ, ⟨q1, hq1, hq1b, hq1a⟩, ⟨qn, hqn, b, hb, hqnb⟩⟩ := Nat.find_spec hex'
  have hmin : ∀ L' : List V, (Main.IsInducedPath Gᶜ L' ∧ (∀ x ∈ L', x ∈ Q) ∧
      (∃ x, L'.head? = some x ∧ x ≠ b0 ∧ ¬ G.Adj x b0) ∧
      (∃ y, L'.getLast? = some y ∧ ∃ b ∈ B, ¬ G.Adj y b)) → Nat.find hex' ≤ L'.length :=
    fun L' h => Nat.find_min' hex' ⟨L', rfl, h⟩
  refine ⟨L, q1, qn, hip, hQ, hq1, hqn, hq1b, hq1a, ⟨b, hb, hqnb⟩, ?_, ?_⟩
  · have key : ∀ i x, 1 ≤ i → L[i]? = some x → x ≠ b0 → ¬ G.Adj x b0 → False := by
      intro i x hi hx hxb hxa
      have hil := lt_of_get hx
      have := hmin (L.drop i) ⟨ip_drop hip hil, fun y hy => hQ y (List.mem_of_mem_drop hy),
        ⟨x, by rw [List.head?_drop]; exact hx, hxb, hxa⟩,
        ⟨qn, by rw [List.getLast?_drop, if_neg (by omega)]; exact hqn, b, hb, hqnb⟩⟩
      simp only [List.length_drop] at this
      omega
    intro x hx hxq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · rw [← List.head?_eq_getElem?, hq1] at hi; exact absurd (Option.some_inj.1 hi).symm hxq
      · omega
    by_cases hxb : x = b0
    · exfalso
      by_cases hlast : i + 1 < L.length
      · have hy : L[i+1]? = some L[i+1] := List.getElem?_eq_getElem hlast
        have hadj := (ip_adj hip hi hy).2 (Or.inl rfl)
        rw [SimpleGraph.compl_adj] at hadj
        refine key (i+1) _ (by omega) hy (fun h => hadj.1 (hxb.trans h.symm)) ?_
        intro h; exact hadj.2 (hxb ▸ h.symm)
      · have : i = L.length - 1 := by omega
        subst this
        rw [List.getLast?_eq_getElem?, hi, Option.some_inj] at hqn
        exact hqnb (hqn ▸ hxb ▸ hb0B b hb)
    · refine ⟨hxb, ?_⟩
      by_contra hxa
      exact key i x hi1 hi hxb hxa
  · intro x hx hxq b' hb'
    by_contra hxb'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := lt_of_get hi
    have hi' : i + 1 < L.length := by
      by_contra h
      have : i = L.length - 1 := by omega
      subst this
      rw [List.getLast?_eq_getElem?, hi, Option.some_inj] at hqn
      exact hxq hqn
    have := hmin (L.take (i+1)) ⟨ip_take hip (by omega),
      fun y hy => hQ y (List.mem_of_mem_take hy),
      ⟨q1, by rw [List.head?_take, if_neg (by omega)]; exact hq1, hq1b, hq1a⟩,
      ⟨x, by rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, hi, Option.some_or],
        b', hb', fun h => hxb' h⟩⟩
    simp only [List.length_take] at this
    omega
end fin5
end SPGT.S13CL
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S13CL
open StrongPerfectGraph
theorem main114 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : OddPrism.IsBerge G) (hK4 : ¬ OddPrism.AppearsIn OddPrism.K4 G)
    (hprism : ¬ OddPrism.ContainsEvenPrism G)
    (A C B : Set V) (hS : OddPrism.IsStepConnected G A C B)
    (F : Set V) (hFS : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : Main.IsConnectedSet G F)
    (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) :
    ¬ ∃ Q : Set V, Q ⊆ (A ∪ B ∪ C ∪ F)ᶜ ∧ Main.IsConnectedSet Gᶜ Q ∧
      (∃ u, OddPrism.IsRightStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ ∃ q ∈ Q, ¬ G.Adj u q) ∧
      (∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q) ∧
      (∃ u, OddPrism.IsLeftStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ ∀ q ∈ Q, G.Adj u q) ∧
      (∀ q ∈ Q, ∃ f ∈ F, G.Adj q f) ∧
      (∀ q ∈ Q, ∃ s ∈ A ∪ B ∪ C, G.Adj q s) ∧
      (∀ q ∈ Q, ¬ OddPrism.IsLeftStar G A C B q) := by
  rintro ⟨Q, hQS, hQc, ⟨b0, hrs0, ⟨fb, hfb, hb0f⟩, qb, hqb, hb0qb⟩, ⟨b', hb'B, q', hq', hb'q'⟩,
    ⟨a0, hl0, ⟨fa, hfa, ha0f⟩, ha0Q⟩, hQF, hQS', hQnl⟩
  have hG' : Main.IsBerge G := hG
  have hnd := not_nd_of_not_appearsIn G hK4
  obtain ⟨hAB, hAC, hBC, ⟨a', ha'A⟩, -, -⟩ := hS.1
  have hQS1 : ∀ q ∈ Q, q ∉ A ∪ B ∪ C := fun q hq h => hQS hq (Or.inl h)
  have hQF1 : ∀ q ∈ Q, q ∉ F := fun q hq h => hQS hq (Or.inr h)
  have hb0F : b0 ∉ F := fun h => hFedges b0 h b' (Or.inl (Or.inr hb'B)) (hrs0.2.1 b' hb'B)
  have ha0F : a0 ∉ F := fun h => hFedges a0 h a' (Or.inl (Or.inl ha'A)) (hl0.2.1 a' ha'A)
  have hab0 : a0 ≠ b0 := ban_ne hS hl0 hrs0
  have hF0 : Main.IsConnectedSet G (insert a0 (insert b0 F)) :=
    conn_insert (conn_insert hFconn hfb hb0f) (Or.inr hfa) ha0f
  obtain ⟨r0, hr0ip, ha0, hb0, hr0F⟩ := path_in hF0 (Set.mem_insert _ _)
    (Or.inr (Set.mem_insert _ _))
  have hr0 : OddPrism.IsBanister G A C B r0 := by
    refine ⟨hr0ip, fun x hx => ?_, a0, b0, ha0, hb0, hl0, hrs0, fun x hx hxa hxb => ?_⟩
    · rcases hr0F x hx with h | h | h
      · exact h ▸ hl0.1
      · exact h ▸ hrs0.1
      · exact hFS h
    · rcases hr0F x hx with h | h | h
      · exact absurd h hxa
      · exact absurd h hxb
      · exact hFedges x h
  have hodds := OddPrism.banister_rung_odd G hG hprism A C B hS r0 hr0
  have hqb' : q' ≠ b0 := by rintro rfl; exact hb'q' (hrs0.2.1 b' hb'B).symm
  have hex : ∃ L : List V, Main.IsInducedPath Gᶜ L ∧ (∀ x ∈ L, x ∈ Q) ∧
      (∃ x, L.head? = some x ∧ x ≠ b0 ∧ ¬ G.Adj x b0) ∧
      (∃ y, L.getLast? = some y ∧ ∃ b ∈ B, ¬ G.Adj y b) := by
    obtain ⟨P, hP, hPh, hPl, hPQ⟩ := path_in hQc hqb hq'
    by_cases hqb0 : qb = b0
    · subst hqb0
      rcases P with _ | ⟨x, t⟩
      · simp at hPh
      · simp only [List.head?_cons, Option.some_inj] at hPh
        subst hPh
        have ht : t ≠ [] := by rintro rfl; simp at hPl; exact hqb' hPl.symm
        obtain ⟨y, hy⟩ : ∃ y, t.head? = some y := by
          rcases t with _ | ⟨y, t⟩
          · exact absurd rfl ht
          · exact ⟨y, rfl⟩
        have hadj := ip_head_adj hP hy
        rw [SimpleGraph.compl_adj] at hadj
        refine ⟨t, ip_tail hP ht, fun z hz => hPQ z (List.mem_cons_of_mem _ hz),
          ⟨y, hy, fun h => hadj.1 h.symm, fun h => hadj.2 h.symm⟩,
          ⟨q', last_tail hPl ht, b', hb'B, fun h => hb'q' h.symm⟩⟩
    · exact ⟨P, hP, hPQ, ⟨qb, hPh, hqb0, fun h => hb0qb h.symm⟩,
        ⟨q', hPl, b', hb'B, fun h => hb'q' h.symm⟩⟩
  obtain ⟨L, q1, qn, hL, hLQ, hq1, hqn, hq1b0', hq1b0, ⟨b2', hb2'B, hqnb2'⟩, hm2, hm3⟩ :=
    min_antipath (fun b hb => hrs0.2.1 b hb) hex
  have hLS : ∀ x ∈ L, x ∉ A ∪ B ∪ C := fun x hx => hQS1 x (hLQ x hx)
  have hLb0 : b0 ∉ L := by
    intro h
    by_cases h1 : b0 = q1
    · exact hq1b0' h1.symm
    · exact (hm2 b0 h h1).1 rfl
  have hqnm : qn ∈ L := List.mem_of_getLast? hqn
  have hqnQ := hLQ qn hqnm
  obtain ⟨fq, hfq, hqnf⟩ := hQF qn hqnQ
  have hFq : Main.IsConnectedSet G (insert qn (insert b0 F)) :=
    conn_insert (conn_insert hFconn hfb hb0f) (Or.inr hfq) hqnf
  obtain ⟨P, hP, hPv, hPb, hPF⟩ := path_in hFq (Set.mem_insert _ _) (Or.inr (Set.mem_insert _ _))
  have hqna0 : qn ≠ a0 := fun h => G.loopless.irrefl a0 (h ▸ ha0Q qn hqnQ)
  have hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases hPF x hx with h | h | h
    · exact h ▸ hQS1 qn hqnQ
    · exact h ▸ hrs0.1
    · exact hFS h
  have hPint : ∀ x ∈ P, x ≠ qn → x ≠ b0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
    intro x hx h1 h2
    rcases hPF x hx with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact hFedges x h
  have hB1 : ∃ b1 ∈ B, G.Adj qn b1 := by
    by_contra hno
    push Not at hno
    apply hQnl qn hqnQ
    obtain ⟨s, hs, hqs⟩ := hQS' qn hqnQ
    refine SPGT.S13.lemma_11_1 G hG hK4 A C B hS r0 hr0 a0 b0 ha0 hb0 qn (hQS1 qn hqnQ) ?_ hno
      P hP hPv hPb (fun x hx => ⟨hPout x hx, ?_⟩) hPint
    · rcases hs with (hs | hs) | hs
      · exact ⟨s, Or.inl hs, hqs⟩
      · exact absurd hqs (hno s hs)
      · exact ⟨s, Or.inr hs, hqs⟩
    · rcases hPF x hx with h | h | h
      · exact h ▸ hqna0
      · exact h ▸ hab0.symm
      · exact fun h' => ha0F (h' ▸ h)
  obtain ⟨b1', hb1'B, hqnb1'⟩ := hB1
  obtain ⟨r1, r2, hst, ⟨b1, hb1X, hb1⟩, ⟨b2, hb2Y, hb2⟩⟩ :=
    hS.2.2.2 {b | b ∈ B ∧ G.Adj qn b} {b | b ∈ B ∧ ¬ G.Adj qn b} ⟨b1', hb1'B, hqnb1'⟩
      ⟨b2', hb2'B, hqnb2'⟩
      (Set.disjoint_left.2 fun x h1 h2 => h2.2 h1.2)
      (by ext x; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto)
  obtain ⟨hb1B, hqnb1⟩ := hb1X
  obtain ⟨hb2B, hqnb2⟩ := hb2Y
  obtain ⟨a1, b1'', ha1, hb1''⟩ := rung_ends hst.1
  obtain ⟨a2, b2'', ha2, hb2''⟩ := rung_ends hst.2.1
  rw [hb1] at hb1''; cases hb1''
  rw [hb2] at hb2''; cases hb2''
  have hodd0 := hodds.2
  have hodd2 := hodds.1 r2 hst.2.1
  have hL2 : 2 ≤ L.length := by
    by_contra hlt
    have hL1 : L.length = 1 := by
      have := List.length_pos_iff.2 hL.1; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hL1
    subst hx
    simp only [List.head?_cons, Option.some_inj] at hq1
    simp only [List.getLast?_singleton, Option.some_inj] at hqn
    subst hq1; subst hqn
    exact n1_case hG' hnd hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2 (hQS1 x hqnQ) (ha0Q x hqnQ).symm
      hqnb1 hq1b0 hqnb2 hq1b0' hP hPv hPb hPout hPint
  have hLb0' : ∀ x ∈ L, x ≠ q1 → G.Adj x b0 := fun x hx h => (hm2 x hx h).2
  have hLb2 : ∀ x ∈ L, x ≠ qn → G.Adj x b2 := fun x hx h => hm3 x hx h b2 hb2B
  have ha0L : ∀ x ∈ L, G.Adj a0 x := fun x hx => ha0Q x (hLQ x hx)
  have hb1L : ∀ x ∈ L, G.Adj b1 x := by
    intro x hx
    by_cases h : x = qn
    · subst h; exact hqnb1.symm
    · exact (hm3 x hx h b1 hb1B).symm
  have hb1S : b1 ∈ A ∪ B ∪ C := Or.inl (Or.inr hb1B)
  have hFY : Main.IsBalanced G F (insert b0 {x | x ∈ L}) := by
    refine SPGT.Tools.lemma_2_6 G hG' F _ ?_ b1 (fun h => hFS h hb1S) ?_ ?_ ?_
    · refine Set.disjoint_left.2 fun f hf hfY => ?_
      rcases hfY with h | h
      · exact hb0F (h ▸ hf)
      · exact hQF1 f (hLQ f h) hf
    · rintro (h | h)
      · exact hrs0.1 (h ▸ hb1S)
      · exact hLS b1 h hb1S
    · rintro y (h | h)
      · rw [h]; exact (hrs0.2.1 b1 hb1B).symm
      · exact hb1L y h
    · intro f hf h; exact hFedges f hf b1 hb1S h.symm
  have hbal : Main.IsBalanced G (A ∪ B ∪ C) (insert b0 {x | x ∈ L}) := by
    refine SPGT.Tools.lemma_2_7_1 G hG' F _ _ ?_ ?_ ?_ hFY hFconn ?_ ?_
    · refine Set.disjoint_left.2 fun f hf hfY => ?_
      rcases hfY with h | h
      · exact hb0F (h ▸ hf)
      · exact hQF1 f (hLQ f h) hf
    · exact Set.disjoint_left.2 fun f hf hs => hFS hf hs
    · refine Set.disjoint_left.2 fun y hy hs => ?_
      rcases hy with h | h
      · exact hrs0.1 (h ▸ hs)
      · exact hLS y h hs
    · rintro y (h | h)
      · rw [h]; exact ⟨fb, hfb, hb0f⟩
      · exact hQF y (hLQ y h)
    · intro f hf s hs; exact hFedges f hf s hs
  exact fin114 hG' hS hr0 ha0 hb0 hst ha1 hb1 ha2 hb2 hodd0 hodd2 hL hL2 hq1 hqn hLS hLb0 hq1b0
    hLb0' hLb2 hqnb2 ha0L hb1L hbal
end SPGT.S13CL
open StrongPerfectGraph.OddPrism in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G)
    (A C B : Set V) (hS : IsStepConnected G A C B)
    (F : Set V) (hFS : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFedges : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) :
    ¬ ∃ Q : Set V, Q ⊆ (A ∪ B ∪ C ∪ F)ᶜ ∧ StrongPerfectGraph.Main.IsConnectedSet Gᶜ Q ∧
      (∃ u, IsRightStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ ∃ q ∈ Q, ¬ G.Adj u q) ∧
      (∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q) ∧
      (∃ u, IsLeftStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ ∀ q ∈ Q, G.Adj u q) ∧
      (∀ q ∈ Q, ∃ f ∈ F, G.Adj q f) ∧
      (∀ q ∈ Q, ∃ s ∈ A ∪ B ∪ C, G.Adj q s) ∧
      (∀ q ∈ Q, ¬ IsLeftStar G A C B q) :=
  SPGT.S13CL.main114 G hG hK4 hprism A C B hS F hFS hFconn hFedges
