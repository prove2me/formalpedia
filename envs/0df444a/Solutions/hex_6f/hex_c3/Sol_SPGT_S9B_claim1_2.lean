-- Prove2me | solution 2 for SPGT.S9B.claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:07.505754+00:00
-- url     : https://prove2.me/submissions/5b1dd122-601c-4028-8b52-ec3d8ed4be70

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_67.hex_dd.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_vertex
import Theorems.hex_06.hex_1e.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_connected
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_0f.hex_84.Thm_SPGT_Tools_isBerge_compl

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9w_par_compl {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V)
    (hne : ∀ u ∈ A ∪ C ∪ B, ∀ v ∈ X ∪ Z ∪ Y, u ≠ v)
    (h : IsParallel G A C B X Z Y) : IsParallel Gᶜ X Z Y B C A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h3 u hu v hv⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h4 u hu v hv⟩
  · intro u hu v hv hc
    exact hc.2 (h2 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))
  · intro u hu v hv hc
    exact hc.2 (h1 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))

theorem S9w_par_rev {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V) :
    IsParallel G A C B X Z Y → IsParallel G B C A Y Z X := by
  rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩

theorem S9w_verts_swap {V : Type*} (L : Striation V) : L.swap.verts = L.verts := by
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts,
    Striation.stripVerts, Striation.antistripVerts, Striation.swap]
  exact Set.union_comm _ _

theorem S9w_excl {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L)
    (i : Fin L.m) (j : Fin L.n) : ¬ (L.Par G i j ∧ L.CoPar G i j) := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ha⟩ := (h.1 i).2.2.2.1
  obtain ⟨x, hx⟩ := (h.2.1 j).2.2.2.1
  exact hc.2.2.2 x hx a (Or.inl ha) (hp.1 a ha x (Or.inl hx)).symm

theorem S9w_bool (a b c d A B C D : Prop) (ea : ¬ (a ∧ A)) (eb : ¬ (b ∧ B)) (ec : ¬ (c ∧ C))
    (ed : ¬ (d ∧ D)) (ta : a ∨ A) (tb : b ∨ B) (tc : c ∨ C) (td : d ∨ D)
    (h : (((a ∧ b) ∨ (A ∧ B)) ∧ ((c ∧ D) ∨ (C ∧ d))) ∨ (((a ∧ B) ∨ (A ∧ b)) ∧ ((c ∧ d) ∨ (C ∧ D)))) :
    (((A ∧ C) ∨ (a ∧ c)) ∧ ((B ∧ d) ∨ (b ∧ D))) ∨ (((A ∧ c) ∨ (a ∧ C)) ∧ ((B ∧ D) ∨ (b ∧ d))) := by
  have hA : A ↔ ¬ a := ⟨fun hA ha => ea ⟨ha, hA⟩, fun h => ta.resolve_left h⟩
  have hB : B ↔ ¬ b := ⟨fun hB hb => eb ⟨hb, hB⟩, fun h => tb.resolve_left h⟩
  have hC : C ↔ ¬ c := ⟨fun hC hc => ec ⟨hc, hC⟩, fun h => tc.resolve_left h⟩
  have hD : D ↔ ¬ d := ⟨fun hD hd => ed ⟨hd, hD⟩, fun h => td.resolve_left h⟩
  rw [hA, hB, hC, hD] at h ⊢
  rcases Classical.em a with ha | ha <;> rcases Classical.em b with hb | hb <;>
    rcases Classical.em c with hc | hc <;> rcases Classical.em d with hd | hd <;> simp_all

theorem S9w_twist_transfer {V : Type*} (G : SimpleGraph V) (L : Striation V) (k k' : Fin L.m)
    (i i' : Fin L.n) (htw : L.IsTwist G k k' i i')
    (e1 : ¬ (L.Par G k i ∧ L.CoPar G k i)) (e2 : ¬ (L.Par G k' i ∧ L.CoPar G k' i))
    (e3 : ¬ (L.Par G k i' ∧ L.CoPar G k i')) (e4 : ¬ (L.Par G k' i' ∧ L.CoPar G k' i'))
    (t1 : L.Par G k i ∨ L.CoPar G k i) (t2 : L.Par G k' i ∨ L.CoPar G k' i)
    (t3 : L.Par G k i' ∨ L.CoPar G k i') (t4 : L.Par G k' i' ∨ L.CoPar G k' i')
    (tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i)
    (tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i) :
    L.swap.IsTwist Gᶜ i i' k k' := by
  have key := S9w_bool _ _ _ _ _ _ _ _ e1 e2 e3 e4 t1 t2 t3 t4 htw
  simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
  · right
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩

theorem S9w_swap {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L) :
    IsStriation Gᶜ L.swap := by
  classical
  have h0 := h
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, htw1, htw2⟩ := h
  have hne : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.X j ∪ L.Z j ∪ L.Y j, u ≠ v :=
    fun i j u hu v hv huv => Set.disjoint_left.mp (hdST i j) hu (huv ▸ hv)
  have hne' : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.Y j ∪ L.Z j ∪ L.X j, u ≠ v := by
    intro i j u hu v hv
    apply hne i j u hu v
    rcases hv with (h | h) | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  -- relation transfer
  have tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i := fun i j hp =>
    S9w_par_compl G _ _ _ _ _ _ (hne i j) hp
  have tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i := fun i j hc =>
    S9w_par_rev _ _ _ _ _ _ _ (S9w_par_compl G _ _ _ _ _ _ (hne' i j) hc)
  have hex := S9w_excl G L h0
  refine ⟨hT, ?_, hdT, hdS, fun i j => (hdST j i).symm, hrT, ?_, hn, hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [compl_compl]; exact hS
  · rw [compl_compl]; exact hrS
  · intro i i' hii' u hu v hv hc
    exact hc.2 (hcompT i i' hii' u hu v hv)
  · intro j j' hjj' u hu v hv
    refine ⟨fun huv => ?_, hantiS j j' hjj' u hu v hv⟩
    subst huv
    exact Set.disjoint_left.mp (hdS j j' hjj') hu hv
  · intro i j
    rcases hpar j i with hp | hc
    · exact Or.inr (tP j i hp)
    · exact Or.inl (tC j i hc)
  · intro i i' hii'
    obtain ⟨k, k', hkk', htw⟩ := htw2 i i' hii'
    exact ⟨k, k', hkk', S9w_twist_transfer G L k k' i i' htw (hex k i) (hex k' i) (hex k i') (hex k' i')
      (hpar k i) (hpar k' i) (hpar k i') (hpar k' i') tP tC⟩
  · intro j j' hjj'
    obtain ⟨l, l', hll', htw⟩ := htw1 j j' hjj'
    refine ⟨l, l', hll', ?_⟩
    have := S9w_twist_transfer G L j j' l l' htw (hex j l) (hex j' l) (hex j l') (hex j' l')
      (hpar j l) (hpar j' l) (hpar j l') (hpar j' l') tP tC
    simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree] at this ⊢
    tauto

theorem S9w_swap_maximal {V : Type*} (G : SimpleGraph V) (L : Striation V)
    (h : IsMaximalStriation G L) : IsMaximalStriation Gᶜ L.swap := by
  refine ⟨S9w_swap G L h.1, fun L' hL' hsub => ?_⟩
  have h2 := S9w_swap Gᶜ L' hL'
  rw [compl_compl] at h2
  apply h.2 L'.swap h2
  rw [S9w_verts_swap, ← S9w_verts_swap L]; exact hsub
theorem S9Bk_ipath_rev {V : Type*} (G : SimpleGraph V) (P : List V) (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem S9Bk_rung_rev {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨S9Bk_ipath_rev G p hp, b, a, by simpa using hb, by simpa using ha, ?_, ?_, ?_⟩
  · intro v hv; exact hB v (List.mem_reverse.1 hv)
  · intro v hv; exact hA v (List.mem_reverse.1 hv)
  · intro v hv h1 h2; exact hC v (List.mem_reverse.1 hv) h2 h1

theorem S9Bk_rung_mem {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) {v : V} (hv : v ∈ p) : v ∈ A ∪ C ∪ B := by
  obtain ⟨_, a, b, _, _, hA, hB, hC⟩ := h
  by_cases hva : v = a
  · exact Or.inl (Or.inl ((hA v hv).2 hva))
  by_cases hvb : v = b
  · exact Or.inr ((hB v hv).2 hvb)
  exact Or.inl (Or.inr (hC v hv hva hvb))

theorem S9Bk_rung_len {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) (hAB : Disjoint A B) : 2 ≤ p.length := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  have haA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).2 rfl
  have hbB : b ∈ B := (hB b (List.mem_of_getLast? hb)).2 rfl
  have hab : a ≠ b := fun e => Set.disjoint_left.1 hAB haA (e ▸ hbB)
  match p, ha, hb with
  | [], ha, _ => simp at ha
  | [x], ha, hb => simp at ha hb; exact absurd (ha.symm.trans hb) hab
  | _ :: _ :: _, _, _ => simp

theorem S9Bk_rung_exists {V : Type*} {G : SimpleGraph V} {A C B : Set V}
    (h : IsStrip G A C B) : ∃ p, IsRung G A C B p := by
  obtain ⟨a, ha⟩ := h.2.2.2.1
  obtain ⟨p, hp, -⟩ := h.2.2.2.2.2 a (Or.inl (Or.inl ha))
  exact ⟨p, hp⟩


section S9Bconn
variable {V : Type*}

theorem S9Bc_reach_closed {G : SimpleGraph V} {X K : Set V}
    (hcl : ∀ a ∈ K, ∀ b ∈ X, G.Adj a b → b ∈ K) :
    ∀ (u v : X), (G.induce X).Reachable u v → ∀ (hu : u.1 ∈ K),
      ∃ hv : v.1 ∈ K, (G.induce K).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  intro u v ⟨w⟩
  induction w with
  | nil => intro hu; exact ⟨hu, .refl _⟩
  | @cons a b c h p ih =>
    intro hu
    have hb : b.1 ∈ K := hcl _ hu _ b.2 h
    obtain ⟨hc, r⟩ := ih hb
    exact ⟨hc, (SimpleGraph.Adj.reachable (show (G.induce K).Adj ⟨a.1, hu⟩ ⟨b.1, hb⟩ from h)).trans r⟩

theorem S9Bc_mem_of_reach {G : SimpleGraph V} {X K : Set V}
    (hcl : ∀ a ∈ K, ∀ b ∈ X, G.Adj a b → b ∈ K) {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (h : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) (huK : u ∈ K) : v ∈ K :=
  (S9Bc_reach_closed hcl _ _ h huK).1

theorem S9Bc_reach_mono {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (h : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce Y).Reachable ⟨u, hXY hu⟩ ⟨v, hXY hv⟩ := by
  let f : G.induce X →g G.induce Y := ⟨fun x => ⟨x.1, hXY x.2⟩, fun h => h⟩
  exact h.map f

theorem S9Bc_adj_reach {G : SimpleGraph V} {Y : Set V} {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (h : G.Adj u v) : (G.induce Y).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce Y).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)

/-- consecutive elements of an induced path are adjacent; all elements are mutually reachable -/
theorem S9Bc_path_reach {G : SimpleGraph V} {Y : Set V} {p : List V}
    (hp : IsInducedPath G p) (hY : ∀ v ∈ p, v ∈ Y) {u v : V} (hu : u ∈ p) (hv : v ∈ p) :
    (G.induce Y).Reachable ⟨u, hY u hu⟩ ⟨v, hY v hv⟩ := by
  obtain ⟨_, _, hadj⟩ := hp
  have key : ∀ k (hk : k < p.length), (G.induce Y).Reachable ⟨p[0]'(by omega), hY _ (List.getElem_mem _)⟩
      ⟨p[k], hY _ (List.getElem_mem _)⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact .refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (S9Bc_adj_reach _ _ ?_)
      have := (hadj ⟨k, by omega⟩ ⟨k + 1, hk⟩).2 (Or.inl rfl)
      simpa using this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (key i hi).symm.trans (key j hj)

theorem S9Bc_not_conn {G : SimpleGraph V} {X P : Set V} {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (huP : u ∈ P) (hvP : v ∉ P) (hcl : ∀ a ∈ P, ∀ b ∈ X, G.Adj a b → b ∈ P) :
    ¬ IsConnectedSet G X := fun h => hvP (S9Bc_mem_of_reach hcl hu hv (h u hu v hv) huP)

/-- a closed connected nonempty subset is a component -/
theorem S9Bc_comp {G : SimpleGraph V} {X C : Set V} (hne : C.Nonempty) (hCX : C ⊆ X)
    (hconn : IsConnectedSet G C) (hcl : ∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C) :
    IsComponentOf G X C := by
  refine ⟨hne, hCX, hconn, fun D hCD hDX hD => ?_⟩
  obtain ⟨c, hc⟩ := hne
  intro d hd
  exact S9Bc_mem_of_reach (fun a ha b hb hab => hcl a ha b (hDX hb) hab) (hCD hc) hd
    (hD c (hCD hc) d hd) hc

/-- components are closed -/
theorem S9Bc_comp_closed {G : SimpleGraph V} {X C : Set V} (h : IsComponentOf G X C) :
    ∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C := by
  intro a ha b hb hab
  obtain ⟨_, hCX, hconn, hmax⟩ := h
  have hD : IsConnectedSet G (C ∪ {b}) := by
    have hr : ∀ x (hx : x ∈ C ∪ {b}), (G.induce (C ∪ {b})).Reachable ⟨a, Or.inl ha⟩ ⟨x, hx⟩ := by
      intro x hx
      rcases hx with hx | hx
      · exact S9Bc_reach_mono Set.subset_union_left ha hx (hconn a ha x hx)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact S9Bc_adj_reach _ _ hab
    intro u hu v hv
    exact (hr u hu).symm.trans (hr v hv)
  exact hmax _ Set.subset_union_left (Set.union_subset hCX (by simpa using hb)) hD (Or.inr rfl)

/-- reachability class -/
def S9Bc_cls (G : SimpleGraph V) (X : Set V) (r : V) : Set V :=
  {v | ∃ (hr : r ∈ X) (hv : v ∈ X), (G.induce X).Reachable ⟨r, hr⟩ ⟨v, hv⟩}

theorem S9Bc_cls_sub {G : SimpleGraph V} {X : Set V} {r : V} : S9Bc_cls G X r ⊆ X :=
  fun _ ⟨_, hv, _⟩ => hv

theorem S9Bc_cls_self {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X) :
    r ∈ S9Bc_cls G X r := ⟨hr, hr, .refl _⟩

theorem S9Bc_cls_closed {G : SimpleGraph V} {X : Set V} {r : V} :
    ∀ a ∈ S9Bc_cls G X r, ∀ b ∈ X, G.Adj a b → b ∈ S9Bc_cls G X r := by
  rintro a ⟨hr, ha, h⟩ b hb hab
  exact ⟨hr, hb, h.trans (S9Bc_adj_reach ha hb hab)⟩

theorem S9Bc_cls_conn {G : SimpleGraph V} {X : Set V} {r : V} :
    IsConnectedSet G (S9Bc_cls G X r) := by
  have key : ∀ v (hv : v ∈ S9Bc_cls G X r) (hr : r ∈ S9Bc_cls G X r),
      (G.induce (S9Bc_cls G X r)).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro v hv hr
    obtain ⟨hrX, hvX, h⟩ := hv
    exact (S9Bc_reach_closed S9Bc_cls_closed _ _ h hr).2
  intro u hu v hv
  have hr : r ∈ S9Bc_cls G X r := S9Bc_cls_self hu.1
  exact (key u hu hr).symm.trans (key v hv hr)

theorem S9Bc_cls_eq {G : SimpleGraph V} {X : Set V} {r y : V} (hy : y ∈ S9Bc_cls G X r) :
    S9Bc_cls G X y = S9Bc_cls G X r := by
  obtain ⟨hr, hyX, hry⟩ := hy
  ext v
  constructor
  · rintro ⟨_, hv, h⟩; exact ⟨hr, hv, hry.trans h⟩
  · rintro ⟨_, hv, h⟩; exact ⟨hyX, hv, hry.symm.trans h⟩

theorem S9Bc_cls_comp {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X) :
    IsComponentOf G X (S9Bc_cls G X r) :=
  S9Bc_comp ⟨r, S9Bc_cls_self hr⟩ S9Bc_cls_sub S9Bc_cls_conn S9Bc_cls_closed

/-- reaching a hub: if every vertex of X reaches some fixed vertex then X is connected -/
theorem S9Bc_conn_of_hub {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X)
    (h : ∀ v (hv : v ∈ X), (G.induce X).Reachable ⟨v, hv⟩ ⟨r, hr⟩) : IsConnectedSet G X :=
  fun u hu v hv => (h u hu).trans (h v hv).symm

theorem S9Bc_singleton_comp {G : SimpleGraph V} {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ b ∈ X, ¬ G.Adj z b) : IsComponentOf G X {z} := by
  refine S9Bc_comp ⟨z, rfl⟩ (by simpa using hz) ?_ ?_
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact .refl _
  · intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha; subst ha; exact absurd hab (h b hb)

end S9Bconn

theorem S9Bs_rung_through {V : Type*} {G : SimpleGraph V} {A C B : Set V} (h : IsStrip G A C B)
    {x : V} (hx : x ∈ A ∪ C ∪ B) : ∃ p, IsRung G A C B p ∧ x ∈ p := by
  apply h.2.2.2.2.2 x
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inr hx
  · exact Or.inl (Or.inr hx)

theorem S9Bs_rung_ends {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : ∃ a b, a ∈ A ∧ b ∈ B ∧ a ∈ p ∧ b ∈ p ∧ p.head? = some a ∧
      p.getLast? = some b := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  exact ⟨a, b, (hA a (List.mem_of_mem_head? ha)).2 rfl, (hB b (List.mem_of_getLast? hb)).2 rfl,
    List.mem_of_mem_head? ha, List.mem_of_getLast? hb, ha, hb⟩

theorem S9Bs_rung2 {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) (hl : p.length = 2) {v : V} (hv : v ∈ p) : v ∈ A ∨ v ∈ B := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  match p, hl, ha, hb, hv, hA, hB with
  | [x, y], _, ha, hb, hv, hA, hB =>
    simp at ha hb hv
    rcases hv with rfl | rfl
    · exact Or.inl ((hA _ (by simp)).2 ha)
    · exact Or.inr ((hB _ (by simp)).2 hb)

/-- `C` is empty when all rungs have two vertices -/
theorem S9Bs_C_empty {V : Type*} {G : SimpleGraph V} {A C B : Set V} (hS : IsStrip G A C B)
    (h2 : ∀ p, IsRung G A C B p → p.length = 2) : C = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨p, hp, hcp⟩ := S9Bs_rung_through hS (Or.inl (Or.inr hc))
  rcases S9Bs_rung2 hp (h2 p hp) hcp with h | h
  · exact Set.disjoint_left.1 hS.2.1 h hc
  · exact Set.disjoint_left.1 hS.2.2.1 h hc

/-- type of an antistrip vertex with respect to a strip, when `Z = ∅` -/
theorem S9Bs_type {V : Type*} {G : SimpleGraph V} {L : Striation V}
    (hpar : ∀ i j, L.Par G i j ∨ L.CoPar G i j) (i : Fin L.m) (j : Fin L.n) (hZ : L.Z j = ∅)
    {v : V} (hv : v ∈ L.antistripVerts j) :
    ((∀ a ∈ L.A i, G.Adj v a) ∧ (∀ u ∈ L.B i ∪ L.C i, ¬ G.Adj v u)) ∨
    ((∀ b ∈ L.B i, G.Adj v b) ∧ (∀ u ∈ L.A i ∪ L.C i, ¬ G.Adj v u)) := by
  have hv' : v ∈ L.X j ∨ v ∈ L.Y j := by
    rcases hv with (h | h) | h
    · exact Or.inl h
    · rw [hZ] at h; exact absurd h (Set.notMem_empty v)
    · exact Or.inr h
  rcases hpar i j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rcases hv' with hv' | hv'
  · exact Or.inl ⟨fun a ha => (h1 a ha v (Or.inl hv')).symm, fun u hu => h3 v hv' u hu⟩
  · exact Or.inr ⟨fun b hb => (h2 b hb v (Or.inl hv')).symm, fun u hu => h4 v hv' u hu⟩
  · exact Or.inr ⟨fun b hb => (h2 b hb v (Or.inl hv')).symm, fun u hu => h4 v hv' u hu⟩
  · exact Or.inl ⟨fun a ha => (h1 a ha v (Or.inl hv')).symm, fun u hu => h3 v hv' u hu⟩

theorem S9Bs_mem_verts_strip {V : Type*} {L : Striation V} {i : Fin L.m} {v : V}
    (h : v ∈ L.stripVerts i) : v ∈ L.verts := Or.inl (Set.mem_iUnion.2 ⟨i, h⟩)

theorem S9Bs_mem_verts_anti {V : Type*} {L : Striation V} {j : Fin L.n} {v : V}
    (h : v ∈ L.antistripVerts j) : v ∈ L.verts := Or.inr (Set.mem_iUnion.2 ⟨j, h⟩)

theorem S9Bs_verts_cases {V : Type*} {L : Striation V} {v : V} (h : v ∈ L.verts) :
    (∃ i, v ∈ L.stripVerts i) ∨ (∃ j, v ∈ L.antistripVerts j) := by
  rcases h with h | h
  · exact Or.inl (Set.mem_iUnion.1 h)
  · exact Or.inr (Set.mem_iUnion.1 h)

theorem S9B1_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (f : V) (hf : f ∉ L.verts) (hres : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (s : V) (hs : s ∈ L.allStripVerts) (hfs : ¬ G.Adj f s) :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL.1
  set Ms : Set V := {v | v ∉ L.verts ∧ ¬ ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj v u}}
    with hMs
  set Ns : Set V := {v | v ∉ L.verts ∧ ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj v u}}
    with hNs
  have hfN : f ∈ Ns := ⟨hf, hres⟩
  set N1 : Set V := S9Bc_cls Gᶜ Ns f with hN1
  set X : Set V := {v | ∀ n ∈ N1, G.Adj v n} with hX
  have hfN1 : f ∈ N1 := S9Bc_cls_self hfN
  have N1sub : ∀ v ∈ N1, v ∈ Ns := fun v hv => S9Bc_cls_sub hv
  -- 9.5 in the complement: the set R of vertices of V(L) not complete to N1 is local for L.swap
  have hGc : IsBerge Gᶜ := (SPGT.Tools.isBerge_compl G).2 hG
  have hEnlc : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
    ⟨hEnl.2, by rw [compl_compl]; exact hEnl.1⟩
  have hOvc : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
    ⟨hOv.2, by rw [compl_compl]; exact hOv.1⟩
  have hLc : IsMaximalStriation Gᶜ L.swap := S9w_swap_maximal G L hL
  have Rloc : IsLocalForStriation Gᶜ L.swap (attachments Gᶜ L.swap.verts N1) := by
    apply StrongPerfectGraph.DoubleSplit.maximal_striation_connected Gᶜ hGc hEnlc hOvc L.swap hLc
    · rw [Set.disjoint_left, S9w_verts_swap]; intro v hv hvV; exact (N1sub v hv).1 hvV
    · exact S9Bc_cls_conn
    · intro n hn
      have hnN := N1sub n hn
      have hset : {v | v ∈ L.swap.verts ∧ Gᶜ.Adj n v} = L.verts \ {u | u ∈ L.verts ∧ G.Adj n u} := by
        rw [S9w_verts_swap]; ext v
        simp only [Set.mem_diff, Set.mem_setOf_eq, SimpleGraph.compl_adj]
        constructor
        · rintro ⟨hv, -, h⟩; exact ⟨hv, fun hh => h hh.2⟩
        · rintro ⟨hv, h⟩
          exact ⟨hv, fun e => by subst e; exact hnN.1 hv, fun hh => h ⟨hv, hh⟩⟩
      rw [hset]
      exact hnN.2
  -- membership in R
  have memR : ∀ v ∈ L.verts, v ∉ X → v ∈ attachments Gᶜ L.swap.verts N1 := by
    intro v hv hvX
    simp only [hX, Set.mem_setOf_eq, not_forall] at hvX
    obtain ⟨n, hn, hvn⟩ := hvX
    refine ⟨by rw [S9w_verts_swap]; exact hv, n, hn, ?_, hvn⟩
    intro e; subst e; exact (N1sub v hn).1 hv
  -- (R3) every rung meets X
  have R3 : ∀ (i : Fin L.m) (p : List V), IsRung G (L.A i) (L.C i) (L.B i) p → ∃ v ∈ p, v ∈ X := by
    intro i p hp
    obtain ⟨v, hvp, hvR⟩ := Rloc.2.2.1 i p (by rw [compl_compl]; exact hp)
    refine ⟨v, hvp, ?_⟩
    by_contra hvX
    exact hvR (memR v (S9Bs_mem_verts_strip (S9Bk_rung_mem hp hvp)) hvX)
  -- (R4) no edge between a strip vertex and an antistrip vertex both outside X
  have R4 : ∀ (i : Fin L.m) (j : Fin L.n) u w, u ∈ L.stripVerts i → w ∈ L.antistripVerts j →
      u ∉ X → w ∉ X → ¬ G.Adj u w := by
    intro i j u w hu hw huX hwX huw
    have := Rloc.2.2.2 w ⟨memR w (S9Bs_mem_verts_anti hw) hwX, Set.mem_iUnion.2 ⟨j, hw⟩⟩
      u ⟨memR u (S9Bs_mem_verts_strip hu) huX, Set.mem_iUnion.2 ⟨i, hu⟩⟩
    exact this.2 huw.symm
  -- N \ N1 ⊆ X
  have NX : ∀ v ∈ Ns, v ∉ N1 → v ∈ X := by
    intro v hv hvN1 n hn
    by_contra hvn
    apply hvN1
    refine S9Bc_cls_closed n hn v hv ⟨fun e => ?_, fun h => hvn h.symm⟩
    subst e; exact hvN1 hn
  -- local attachments of components of M
  have Mloc : ∀ m ∈ Ms, IsLocalForStriation G L (attachments G L.verts (S9Bc_cls G Ms m)) := by
    intro m hm
    apply StrongPerfectGraph.DoubleSplit.maximal_striation_connected G hG hEnl hOv L hL
    · rw [Set.disjoint_left]; intro v hv hvV; exact (S9Bc_cls_sub hv).1 hvV
    · exact S9Bc_cls_conn
    · intro v hv
      exact (StrongPerfectGraph.DoubleSplit.maximal_striation_vertex G hG hEnl hOv L hL v
        (S9Bc_cls_sub hv).1).resolve_right (S9Bc_cls_sub hv).2
  obtain ⟨i, hsi⟩ := Set.mem_iUnion.1 hs
  have hsX : s ∉ X := fun h => hfs (h f hfN1).symm
  set Wset : Set V := (X ∪ Ns)ᶜ with hWset
  have hsW : s ∈ Wset := by
    rintro (h | h)
    · exact hsX h
    · exact h.1 (S9Bs_mem_verts_strip hsi)
  set U : Set V := S9Bc_cls G Wset s with hU
  -- the closed set Q
  set Q : Set V := (L.stripVerts i \ X) ∪ {m | m ∈ Ms ∧ m ∉ X ∧
    ∃ p ∈ attachments G L.verts (S9Bc_cls G Ms m), p ∈ L.stripVerts i ∧ p ∉ X} with hQ
  have hQcl : ∀ q ∈ Q, ∀ w ∈ Wset, G.Adj q w → w ∈ Q := by
    intro q hq w hw hqw
    have hwX : w ∉ X := fun h => hw (Or.inl h)
    have hwN : w ∉ Ns := fun h => hw (Or.inr h)
    rcases hq with ⟨hqi, hqX⟩ | ⟨hqM, hqX, p, hpatt, hpi, hpX⟩
    · by_cases hwV : w ∈ L.verts
      · rcases S9Bs_verts_cases hwV with ⟨k, hk⟩ | ⟨j, hj⟩
        · by_cases hki : i = k
          · subst hki; exact Or.inl ⟨hk, hwX⟩
          · exact absurd hqw (hantiS i k hki q hqi w hk)
        · exact absurd hqw (R4 i j q w hqi hj hqX hwX)
      · have hwM : w ∈ Ms := ⟨hwV, fun h => hwN ⟨hwV, h⟩⟩
        exact Or.inr ⟨hwM, hwX, q, ⟨S9Bs_mem_verts_strip hqi, w, S9Bc_cls_self hwM, hqw⟩, hqi, hqX⟩
    · by_cases hwV : w ∈ L.verts
      · have hwatt : w ∈ attachments G L.verts (S9Bc_cls G Ms q) :=
          ⟨hwV, q, S9Bc_cls_self hqM, hqw.symm⟩
        rcases S9Bs_verts_cases hwV with ⟨k, hk⟩ | ⟨j, hj⟩
        · have := (Mloc q hqM).2.1 k i ⟨w, hwatt, hk⟩ ⟨p, hpatt, hpi⟩
          subst this; exact Or.inl ⟨hk, hwX⟩
        · have := (Mloc q hqM).2.2.2 p ⟨hpatt, Set.mem_iUnion.2 ⟨i, hpi⟩⟩
            w ⟨hwatt, Set.mem_iUnion.2 ⟨j, hj⟩⟩
          exact absurd this (R4 i j p w hpi hj hpX hwX)
      · have hwM : w ∈ Ms := ⟨hwV, fun h => hwN ⟨hwV, h⟩⟩
        have hwcls : w ∈ S9Bc_cls G Ms q := S9Bc_cls_closed q (S9Bc_cls_self hqM) w hwM hqw
        refine Or.inr ⟨hwM, hwX, p, ?_, hpi, hpX⟩
        rw [S9Bc_cls_eq hwcls]; exact hpatt
  have hsQ : s ∈ Q := Or.inl ⟨hsi, hsX⟩
  have UQ : ∀ v ∈ U, v ∈ Q := by
    rintro v ⟨h0, hv, hr⟩
    exact S9Bc_mem_of_reach hQcl h0 hv hr hsQ
  have UW : ∀ v ∈ U, v ∈ Wset := fun v hv => S9Bc_cls_sub hv
  -- no vertex of another strip has a neighbour in U
  have Uother : ∀ k, k ≠ i → ∀ t ∈ L.stripVerts k, ∀ u ∈ U, ¬ G.Adj t u := by
    intro k hk t ht u hu htu
    rcases UQ u hu with ⟨hui, -⟩ | ⟨huM, -, p, hpatt, hpi, -⟩
    · exact hantiS k i hk t ht u hui htu
    · have := (Mloc u huM).2.1 k i
        ⟨t, ⟨S9Bs_mem_verts_strip ht, u, S9Bc_cls_self huM, htu⟩, ht⟩ ⟨p, hpatt, hpi⟩
      exact hk this
  have Uverts : ∀ k, k ≠ i → ∀ t ∈ L.stripVerts k, t ∉ U := by
    intro k hk t ht htU
    rcases UQ t htU with ⟨hti, -⟩ | ⟨htM, -⟩
    · exact Set.disjoint_left.1 (hdS k i hk) ht hti
    · exact htM.1 (S9Bs_mem_verts_strip ht)
  set X' : Set V := {x | x ∈ X ∧ ∃ w ∈ U, G.Adj x w} with hX'
  -- X' is nonempty: walk along a rung through s
  have hX'ne : X'.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨p, hp, hsp⟩ := S9Bs_rung_through (hS i) hsi
    obtain ⟨v, hvp, hvX⟩ := R3 i p hp
    have hcl : ∀ a ∈ U, ∀ b ∈ {y | y ∈ p}, G.Adj a b → b ∈ U := by
      intro a ha b hb hab
      have hbi : b ∈ L.stripVerts i := S9Bk_rung_mem hp hb
      by_cases hbX : b ∈ X
      · have : b ∈ X' := ⟨hbX, a, ha, hab.symm⟩
        rw [hne] at this; exact absurd this (Set.notMem_empty b)
      · have hbW : b ∈ Wset := by
          rintro (h | h)
          · exact hbX h
          · exact h.1 (S9Bs_mem_verts_strip hbi)
        exact S9Bc_cls_closed a ha b hbW hab
    have hvU := S9Bc_mem_of_reach (X := {y | y ∈ p}) hcl hsp hvp
      (S9Bc_path_reach hp.1 (fun y hy => hy) hsp hvp) (S9Bc_cls_self hsW)
    exact UW v hvU (Or.inl hvX)
  obtain ⟨x', hx'⟩ := hX'ne
  set B : Set V := N1 ∪ X' with hB
  obtain ⟨k, hk⟩ : ∃ k : Fin L.m, k ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
  -- a vertex of X in S_k
  obtain ⟨pk, hpk⟩ := S9Bk_rung_exists (hS k)
  obtain ⟨x2, hx2p, hx2X⟩ := R3 k pk hpk
  have hx2k : x2 ∈ L.stripVerts k := S9Bk_rung_mem hpk hx2p
  have hx2B : x2 ∉ B := by
    rintro (h | h)
    · exact (N1sub x2 h).1 (S9Bs_mem_verts_strip hx2k)
    · obtain ⟨-, w, hw, hxw⟩ := h
      exact Uother k hk x2 hx2k w hw hxw
  have hsB : s ∉ B := by
    rintro (h | h)
    · exact (N1sub s h).1 (S9Bs_mem_verts_strip hsi)
    · exact hsX h.1
  have hUB : ∀ v ∈ U, v ∉ B := by
    intro v hv hvB
    rcases hvB with h | h
    · exact UW v hv (Or.inr (N1sub v h))
    · exact UW v hv (Or.inl h.1)
  have hclU : ∀ a ∈ U, ∀ b ∈ Bᶜ, G.Adj a b → b ∈ U := by
    intro a ha b hb hab
    have hbW : b ∈ Wset := by
      rintro (h | h)
      · exact hb (Or.inr ⟨h, a, ha, hab.symm⟩)
      · by_cases hbN1 : b ∈ N1
        · exact hb (Or.inl hbN1)
        · exact hb (Or.inr ⟨NX b h hbN1, a, ha, hab.symm⟩)
    exact S9Bc_cls_closed a ha b hbW hab
  have hclN1 : ∀ a ∈ N1, ∀ b ∈ B, Gᶜ.Adj a b → b ∈ N1 := by
    intro a ha b hb hab
    rcases hb with h | h
    · exact h
    · exact absurd (h.1 a ha).symm hab.2
  have hx'N1 : x' ∉ N1 := fun h => G.irrefl (hx'.1 x' h)
  have hskew : IsSkewPartition G Bᶜ B := by
    refine ⟨disjoint_compl_left, Set.compl_union_self B, ?_, ?_⟩
    · exact S9Bc_not_conn (X := Bᶜ) (P := U) hsB hx2B (S9Bc_cls_self hsW)
        (fun h => Uverts k hk x2 hx2k h) hclU
    · exact S9Bc_not_conn (G := Gᶜ) (X := B) (P := N1) (Or.inl hfN1) (Or.inr hx') hfN1
        hx'N1 hclN1
  have hloose : SPGT.IsLoose G Bᶜ B := by
    right
    exact ⟨x2, hx2B, N1, S9Bc_comp ⟨f, hfN1⟩ (fun v hv => Or.inl hv) S9Bc_cls_conn hclN1,
      fun n hn => hx2X n hn⟩
  exact SPGT.Tools.lemma_4_2 G hG Bᶜ B hskew hloose

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (f : V) (hf : f ∉ L.verts) (hres : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (s : V) (hs : s ∈ L.allStripVerts) (hfs : ¬ G.Adj f s) :
    AdmitsBalancedSkewPartition G :=
  S9B1_main G hG hEnl hOv L hL f hf hres s hs hfs
