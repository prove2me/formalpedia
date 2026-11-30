-- Prove2me | solution 1 for SPGT.S9B.claim3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:23.178849+00:00
-- url     : https://prove2.me/submissions/2b0f4791-2af2-4996-9146-70c14134ef88

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_93.hex_29.Thm_SPGT_S9B_rungs_or_antirungs_short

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

theorem S9Bc_path_full {V : Type*} {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p)
    {a b : V} (ha : p.head? = some a) (hb : p.getLast? = some b) {S : Set V}
    (hS : ∀ v ∈ S, v ∈ p) (haS : a ∈ S) (hbS : b ∈ S)
    (hr : (G.induce S).Reachable ⟨a, haS⟩ ⟨b, hbS⟩) : ∀ v ∈ p, v ∈ S := by
  obtain ⟨hne, hnd, hadj⟩ := hp
  intro v hv
  by_contra hvS
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hlen : 0 < p.length := List.length_pos_iff.2 hne
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at ha
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
  have ha' := Option.some.inj ha
  have hb' := Option.some.inj hb
  let P : Set V := {u | u ∈ S ∧ ∃ i, ∃ hi : i < p.length, p[i] = u ∧ i < k}
  have hcl : ∀ u ∈ P, ∀ w ∈ S, G.Adj u w → w ∈ P := by
    rintro u ⟨huS, i, hi, rfl, hik⟩ w hwS huw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hS _ hwS)
    have := (hadj ⟨i, hi⟩ ⟨j, hj⟩).1 (by simpa using huw)
    simp only at this
    refine ⟨hwS, j, hj, rfl, ?_⟩
    have hjk : j ≠ k := fun e => hvS (by subst e; exact hwS)
    omega
  have hk0 : k ≠ 0 := by
    intro e
    have : p[k] = a := by subst e; exact ha'
    exact hvS (this ▸ haS)
  have haP : a ∈ P := ⟨haS, 0, hlen, ha', by omega⟩
  obtain ⟨-, i, hi, hib, hik⟩ := S9Bc_mem_of_reach hcl haS hbS hr haP
  have : i = p.length - 1 := (hnd.getElem_inj_iff).1 (hib.trans hb'.symm)
  omega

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

theorem S9Bj_twojoin {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Striation V) (hL : IsStriation G L) (hZ : ∀ j, L.Z j = ∅) (i : Fin L.m) (W : Set V)
    (hWV : ∀ w ∈ W, w ∉ L.verts)
    (hWadj : ∀ w ∈ W, ∀ v, G.Adj w v → v ∈ W ∪ L.stripVerts i)
    (hWreach : ∀ w (hw : w ∈ W), ∃ s, ∃ hs : s ∈ L.stripVerts i,
      (G.induce (W ∪ L.stripVerts i)).Reachable ⟨w, Or.inl hw⟩ ⟨s, Or.inr hs⟩)
    (hOutAdj : ∀ v, v ∉ L.verts → v ∉ W → ∀ s ∈ L.stripVerts i, ¬ G.Adj v s)
    (hOut : ∀ v (hv : v ∉ W ∪ L.stripVerts i), v ∉ L.verts → ∃ s, ∃ hs : s ∉ W ∪ L.stripVerts i,
      s ∈ L.verts ∧ (G.induce (W ∪ L.stripVerts i)ᶜ).Reachable ⟨v, hv⟩ ⟨s, hs⟩)
    (hbig : W.Nonempty ∨ (L.C i).Nonempty ∨ ¬ (L.A i).Subsingleton ∨ ¬ (L.B i).Subsingleton) :
    IsProperTwoJoin G := by
  classical
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL
  set X1 : Set V := W ∪ L.stripVerts i with hX1
  set A2 : Set V := {v | v ∉ X1 ∧ ∃ a ∈ L.A i, G.Adj v a} with hA2
  set B2 : Set V := {v | v ∉ X1 ∧ ∃ b ∈ L.B i, G.Adj v b} with hB2
  -- antistrip vertices are outside X1
  have antiX : ∀ j v, v ∈ L.antistripVerts j → v ∉ X1 := by
    intro j v hv hvX
    rcases hvX with hvW | hvS
    · exact hWV v hvW (S9Bs_mem_verts_anti hv)
    · exact Set.disjoint_left.1 (hdST i j) hvS hv
  -- classification of vertices outside X1
  have cases2 : ∀ v, v ∉ X1 → (∀ u ∈ X1, ¬ G.Adj u v) ∨ (∃ j, v ∈ L.antistripVerts j) := by
    intro v hv
    by_cases hvV : v ∈ L.verts
    · rcases S9Bs_verts_cases hvV with ⟨k, hk⟩ | hj
      · left
        intro u hu huv
        rcases hu with huW | huS
        · exact hv (hWadj u huW v huv)
        · have hki : i ≠ k := fun e => hv (Or.inr (e ▸ hk))
          exact hantiS i k hki u huS v hk huv
      · exact Or.inr hj
    · left
      intro u hu huv
      rcases hu with huW | huS
      · exact hv (hWadj u huW v huv)
      · exact hOutAdj v hvV (fun h => hv (Or.inl h)) u huS huv.symm
  have typ : ∀ j v, v ∈ L.antistripVerts j →
      ((∀ a ∈ L.A i, G.Adj v a) ∧ (∀ u ∈ X1, u ∉ L.A i → ¬ G.Adj u v)) ∨
      ((∀ b ∈ L.B i, G.Adj v b) ∧ (∀ u ∈ X1, u ∉ L.B i → ¬ G.Adj u v)) := by
    intro j v hv
    have hvX := antiX j v hv
    rcases S9Bs_type hpar i j (hZ j) hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, fun u hu hua huv => ?_⟩
      rcases hu with huW | huS
      · exact hvX (hWadj u huW v huv)
      · rcases huS with (h | h) | h
        · exact hua h
        · exact h2 u (Or.inr h) huv.symm
        · exact h2 u (Or.inl h) huv.symm
    · refine Or.inr ⟨h1, fun u hu hub huv => ?_⟩
      rcases hu with huW | huS
      · exact hvX (hWadj u huW v huv)
      · rcases huS with (h | h) | h
        · exact h2 u (Or.inl h) huv.symm
        · exact h2 u (Or.inr h) huv.symm
        · exact hub h
  have hAi := (hS i).2.2.2.1
  have hBi := (hS i).2.2.2.2.1
  have AX : ∀ a ∈ L.A i, a ∈ X1 := fun a ha => Or.inr (Or.inl (Or.inl ha))
  have BX : ∀ b ∈ L.B i, b ∈ X1 := fun b hb => Or.inr (Or.inr hb)
  -- every antistrip contributes to A2 and B2
  have split : ∀ j, ∃ x ∈ L.antistripVerts j, x ∈ A2 ∧ ∃ y ∈ L.antistripVerts j, y ∈ B2 := by
    intro j
    obtain ⟨x, hx⟩ := (hT j).2.2.2.1
    obtain ⟨y, hy⟩ := (hT j).2.2.2.2.1
    have hxT : x ∈ L.antistripVerts j := Or.inl (Or.inl hx)
    have hyT : y ∈ L.antistripVerts j := Or.inr hy
    obtain ⟨a, ha⟩ := hAi
    obtain ⟨b, hb⟩ := hBi
    rcases hpar i j with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
    · exact ⟨x, hxT, ⟨antiX j x hxT, a, ha, (h1 a ha x (Or.inl hx)).symm⟩, y, hyT,
        ⟨antiX j y hyT, b, hb, (h2 b hb y (Or.inl hy)).symm⟩⟩
    · exact ⟨y, hyT, ⟨antiX j y hyT, a, ha, (h1 a ha y (Or.inl hy)).symm⟩, x, hxT,
        ⟨antiX j x hxT, b, hb, (h2 b hb x (Or.inl hx)).symm⟩⟩
  have i0 : (0 : ℕ) < L.n := by omega
  have i1 : (1 : ℕ) < L.n := by omega
  obtain ⟨α0, hα0T, hα0, β0, hβ0T, hβ0⟩ := split ⟨0, i0⟩
  obtain ⟨α1, hα1T, hα1, β1, hβ1T, hβ1⟩ := split ⟨1, i1⟩
  have h01 : (⟨0, i0⟩ : Fin L.n) ≠ ⟨1, i1⟩ := by simp [Fin.ext_iff]
  -- reachability in X2 to the hubs α0, β0
  set X2 : Set V := X1ᶜ with hX2
  have hubT : ∀ j v (hv : v ∈ L.antistripVerts j),
      (G.induce X2).Reachable ⟨v, antiX j v hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, antiX j v hv⟩ ⟨β0, hβ0.1⟩ := by
    intro j v hv
    have r1 : ∀ t (ht : t ∈ L.antistripVerts ⟨1, i1⟩),
        (G.induce X2).Reachable ⟨t, antiX _ t ht⟩ ⟨α0, hα0.1⟩ ∧
        (G.induce X2).Reachable ⟨t, antiX _ t ht⟩ ⟨β0, hβ0.1⟩ := fun t ht =>
      ⟨S9Bc_adj_reach _ _ (hcompT _ _ h01.symm t ht α0 hα0T),
        S9Bc_adj_reach _ _ (hcompT _ _ h01.symm t ht β0 hβ0T)⟩
    by_cases hj : j = ⟨1, i1⟩
    · subst hj; exact r1 v hv
    · have e := S9Bc_adj_reach (G := G) (Y := X2) (antiX j v hv) (antiX _ α1 hα1T)
        (hcompT j _ hj v hv α1 hα1T)
      exact ⟨e.trans (r1 α1 hα1T).1, e.trans (r1 α1 hα1T).2⟩
  have hubV : ∀ v (hv : v ∉ X1), v ∈ L.verts →
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨β0, hβ0.1⟩ := by
    intro v hv hvV
    rcases S9Bs_verts_cases hvV with ⟨k, hk⟩ | ⟨j, hj⟩
    · have hki : k ≠ i := fun e => hv (Or.inr (e ▸ hk))
      have hSk : ∀ u ∈ L.stripVerts k, u ∉ X1 := by
        intro u hu huX
        rcases huX with huW | huS
        · exact hWV u huW (S9Bs_mem_verts_strip hu)
        · exact Set.disjoint_left.1 (hdS k i hki) hu huS
      obtain ⟨p, hp, hvp⟩ := S9Bs_rung_through (hS k) hk
      obtain ⟨a', -, ha'A, -, ha'p, -, -, -⟩ := S9Bs_rung_ends hp
      have hpX : ∀ u ∈ p, u ∈ X2 := fun u hu => hSk u (S9Bk_rung_mem hp hu)
      have r := S9Bc_path_reach hp.1 hpX hvp ha'p
      -- a' adjacent to some vertex of T_0
      obtain ⟨x, hx⟩ := (hT ⟨0, i0⟩).2.2.2.1
      obtain ⟨y, hy⟩ := (hT ⟨0, i0⟩).2.2.2.2.1
      have hxT : x ∈ L.antistripVerts ⟨0, i0⟩ := Or.inl (Or.inl hx)
      have hyT : y ∈ L.antistripVerts ⟨0, i0⟩ := Or.inr hy
      rcases hpar k ⟨0, i0⟩ with ⟨h1, -, -, -⟩ | ⟨h1, -, -, -⟩
      · have e := S9Bc_adj_reach (G := G) (Y := X2) (hpX a' ha'p) (antiX _ x hxT)
          (h1 a' ha'A x (Or.inl hx))
        exact ⟨r.trans (e.trans (hubT _ x hxT).1), r.trans (e.trans (hubT _ x hxT).2)⟩
      · have e := S9Bc_adj_reach (G := G) (Y := X2) (hpX a' ha'p) (antiX _ y hyT)
          (h1 a' ha'A y (Or.inl hy))
        exact ⟨r.trans (e.trans (hubT _ y hyT).1), r.trans (e.trans (hubT _ y hyT).2)⟩
    · exact hubT j v hj
  have hub : ∀ v (hv : v ∉ X1),
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨β0, hβ0.1⟩ := by
    intro v hv
    by_cases hvV : v ∈ L.verts
    · exact hubV v hv hvV
    · obtain ⟨s, hs, hsV, r⟩ := hOut v hv hvV
      exact ⟨r.trans (hubV s hs hsV).1, r.trans (hubV s hs hsV).2⟩
  -- reachability in X1 to A_i and B_i
  have reachS : ∀ x (hx : x ∈ L.stripVerts i), ∃ a, ∃ ha : a ∈ L.A i, ∃ b, ∃ hb : b ∈ L.B i,
      (G.induce X1).Reachable ⟨x, Or.inr hx⟩ ⟨a, AX a ha⟩ ∧
      (G.induce X1).Reachable ⟨x, Or.inr hx⟩ ⟨b, BX b hb⟩ := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := S9Bs_rung_through (hS i) hx
    obtain ⟨a, b, ha, hb, hap, hbp, -, -⟩ := S9Bs_rung_ends hp
    have hpX : ∀ u ∈ p, u ∈ X1 := fun u hu => Or.inr (S9Bk_rung_mem hp hu)
    exact ⟨a, ha, b, hb, S9Bc_path_reach hp.1 hpX hxp hap, S9Bc_path_reach hp.1 hpX hxp hbp⟩
  have reach1 : ∀ x (hx : x ∈ X1), ∃ a, ∃ ha : a ∈ L.A i, ∃ b, ∃ hb : b ∈ L.B i,
      (G.induce X1).Reachable ⟨x, hx⟩ ⟨a, AX a ha⟩ ∧
      (G.induce X1).Reachable ⟨x, hx⟩ ⟨b, BX b hb⟩ := by
    intro x hx
    rcases hx with hxW | hxS
    · obtain ⟨s, hs, r⟩ := hWreach x hxW
      obtain ⟨a, ha, b, hb, r1, r2⟩ := reachS s hs
      exact ⟨a, ha, b, hb, r.trans r1, r.trans r2⟩
    · exact reachS x hxS
  refine ⟨X1, X2, L.A i, L.B i, A2, B2, disjoint_compl_right, Set.union_compl_self _, hAi, hBi,
    ⟨α0, hα0⟩, ⟨β0, hβ0⟩, (hS i).1, ?_, AX, BX, fun v hv => hv.1, fun v hv => hv.1, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- A2, B2 disjoint
    rw [Set.disjoint_left]
    rintro v ⟨hvX, a, ha, hva⟩ ⟨-, b, hb, hvb⟩
    rcases cases2 v hvX with h | ⟨j, hj⟩
    · exact h a (AX a ha) hva.symm
    · rcases typ j v hj with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2 b (BX b hb) (fun h => Set.disjoint_left.1 (hS i).1 h hb) hvb.symm
      · exact h2 a (AX a ha) (fun h => Set.disjoint_left.1 (hS i).1 ha h) hva.symm
  · -- adjacency
    intro u hu v hv
    constructor
    · intro huv
      rcases cases2 v hv with h | ⟨j, hj⟩
      · exact absurd huv (h u hu)
      · rcases typ j v hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hua : u ∈ L.A i
          · exact Or.inl ⟨hua, hv, u, hua, huv.symm⟩
          · exact absurd huv (h2 u hu hua)
        · by_cases hub : u ∈ L.B i
          · exact Or.inr ⟨hub, hv, u, hub, huv.symm⟩
          · exact absurd huv (h2 u hu hub)
    · rintro (⟨hua, -, a, ha, hva⟩ | ⟨hub, -, b, hb, hvb⟩)
      · rcases cases2 v hv with h | ⟨j, hj⟩
        · exact absurd hva.symm (h a (AX a ha))
        · rcases typ j v hj with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact (h1 u hua).symm
          · exact absurd hva.symm (h2 a (AX a ha) (fun h => Set.disjoint_left.1 (hS i).1 ha h))
      · rcases cases2 v hv with h | ⟨j, hj⟩
        · exact absurd hvb.symm (h b (BX b hb))
        · rcases typ j v hj with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd hvb.symm (h2 b (BX b hb) (fun h => Set.disjoint_left.1 (hS i).1 h hb))
          · exact (h1 u hub).symm
  · -- components of X1
    intro C hC
    obtain ⟨x, hx⟩ := hC.1
    have hxX := hC.2.1 hx
    obtain ⟨a, ha, b, hb, r1, r2⟩ := reach1 x hxX
    exact ⟨⟨a, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r1 hx, ha⟩,
      ⟨b, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r2 hx, hb⟩⟩
  · -- components of X2
    intro C hC
    obtain ⟨x, hx⟩ := hC.1
    have hxX : x ∉ X1 := hC.2.1 hx
    obtain ⟨r1, r2⟩ := hub x hxX
    exact ⟨⟨α0, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r1 hx, hα0⟩,
      ⟨β0, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r2 hx, hβ0⟩⟩
  · -- odd path clause for X1
    intro p a b hA hB hp hpX ha hb
    have hbig' : W.Nonempty ∨ (L.C i).Nonempty := by
      rcases hbig with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hA ▸ Set.subsingleton_singleton) h
      · exact absurd (hB ▸ Set.subsingleton_singleton) h
    have haS : a ∈ L.stripVerts i := Or.inl (Or.inl (hA ▸ rfl))
    have hbS : b ∈ L.stripVerts i := Or.inr (hB ▸ rfl)
    have hSp : ∀ v ∈ L.stripVerts i, v ∈ p := by
      intro v hv
      have : v ∈ {v | v ∈ p} := hpX ▸ (Or.inr hv : v ∈ X1)
      exact this
    -- a reaches b inside V(S_i)
    have hrab : (G.induce (L.stripVerts i)).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ := by
      obtain ⟨q, hq, haq⟩ := S9Bs_rung_through (hS i) haS
      obtain ⟨a', b', -, hb', -, hb'q, -, -⟩ := S9Bs_rung_ends hq
      have : b' = b := by rw [hB] at hb'; exact hb'
      subst this
      exact S9Bc_path_reach hq.1 (fun u hu => S9Bk_rung_mem hq hu) haq hb'q
    have hpS := S9Bc_path_full hp ha hb hSp haS hbS hrab
    have hW0 : ∀ w, w ∉ W := by
      intro w hw
      have : w ∈ {v | v ∈ p} := hpX ▸ (Or.inl hw : w ∈ X1)
      exact hWV w hw (S9Bs_mem_verts_strip (hpS w this))
    have hC : (L.C i).Nonempty := hbig'.resolve_left (fun ⟨w, hw⟩ => hW0 w hw)
    have hrung : IsRung G (L.A i) (L.C i) (L.B i) p := by
      refine ⟨hp, a, b, ha, hb, ?_, ?_, ?_⟩
      · intro v _; rw [hA]; exact Iff.rfl
      · intro v _; rw [hB]; exact Iff.rfl
      · intro v hv hva hvb
        rcases hpS v hv with (h | h) | h
        · rw [hA] at h; exact absurd h hva
        · exact h
        · rw [hB] at h; exact absurd h hvb
    have hodd := hrS i p hrung
    refine ⟨?_, hodd⟩
    by_contra hlt
    have h1 : p.length - 1 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    obtain ⟨c, hc⟩ := hC
    have hcp : c ∈ p := hSp c (Or.inl (Or.inr hc))
    have hl2 : p.length = 2 := by have := List.length_pos_of_mem hcp; omega
    rcases S9Bs_rung2 hrung hl2 hcp with h | h
    · exact Set.disjoint_left.1 (hS i).2.1 h hc
    · exact Set.disjoint_left.1 (hS i).2.2.1 h hc
  · -- odd path clause for X2: A2 is not a singleton
    intro p a b hA _ _ _ _ _
    exfalso
    have e0 : α0 = a := by rw [hA] at hα0; exact hα0
    have e1 : α1 = a := by rw [hA] at hα1; exact hα1
    exact Set.disjoint_left.1 (hdT _ _ h01) hα0T (e0.trans e1.symm ▸ hα1T)

/-- in a strip whose parts are `{a}, ∅, {b}`, `a` and `b` are joined by an edge of the graph -/
theorem S9B3_adj {V : Type*} {G : SimpleGraph V} {A C B : Set V} (hS : IsStrip G A C B)
    (hC : C = ∅) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAs : A.Subsingleton) (hBs : B.Subsingleton) :
    G.Adj a b := by
  obtain ⟨p, hp, -⟩ := S9Bs_rung_through hS (Or.inl (Or.inl ha))
  have hl := S9Bk_rung_len hp hS.1
  obtain ⟨⟨hne, hnd, hadj⟩, a', b', ha', hb', hA, hB, hCm⟩ := hp
  have h0 : p[0]'(by omega) = a' := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha'; exact Option.some.inj ha'
  have ha'A : a' ∈ A := (hA a' (List.mem_of_mem_head? ha')).2 rfl
  have e1 : a' = a := hAs ha'A ha
  have hmem : p[1]'(by omega) ∈ p := List.getElem_mem _
  have h1 : p[1]'(by omega) ∈ B := by
    have hne1 : p[1]'(by omega) ≠ a' := by
      rw [← h0]; intro e
      have := (hnd.getElem_inj_iff).1 e; omega
    by_cases hb1 : p[1]'(by omega) = b'
    · exact (hB _ hmem).2 hb1
    · have := hCm _ hmem hne1 hb1; rw [hC] at this; exact absurd this (Set.notMem_empty _)
  have e2 : p[1]'(by omega) = b := hBs h1 hb
  have := (hadj ⟨0, by omega⟩ ⟨1, by omega⟩).2 (Or.inl rfl)
  simp only [List.get_eq_getElem] at this
  rw [h0, e1, e2] at this
  exact this

theorem S9B3_double_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Striation V) (hL : IsStriation G L) (hV : ∀ v : V, v ∈ L.verts)
    (hs : ∀ i, L.C i = ∅ ∧ (L.A i).Subsingleton ∧ (L.B i).Subsingleton)
    (ht : ∀ j, L.Z j = ∅ ∧ (L.X j).Subsingleton ∧ (L.Y j).Subsingleton) : IsDoubleSplit G := by
  classical
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL
  choose a ha using fun i => (hS i).2.2.2.1
  choose b hb using fun i => (hS i).2.2.2.2.1
  choose x hx using fun j => (hT j).2.2.2.1
  choose y hy using fun j => (hT j).2.2.2.2.1
  let f : ((Fin L.m × Bool) ⊕ (Fin L.n × Bool)) → V := fun s =>
    match s with
    | Sum.inl (i, false) => a i
    | Sum.inl (i, true) => b i
    | Sum.inr (j, false) => x j
    | Sum.inr (j, true) => y j
  have memS : ∀ i (t : Bool), f (Sum.inl (i, t)) ∈ L.stripVerts i := by
    intro i t; cases t
    · exact Or.inl (Or.inl (ha i))
    · exact Or.inr (hb i)
  have memT : ∀ j (t : Bool), f (Sum.inr (j, t)) ∈ L.antistripVerts j := by
    intro j t; cases t
    · exact Or.inl (Or.inl (hx j))
    · exact Or.inr (hy j)
  have hab : ∀ i, a i ≠ b i := fun i e => Set.disjoint_left.1 (hS i).1 (ha i) (e ▸ hb i)
  have hxy : ∀ j, x j ≠ y j := fun j e => Set.disjoint_left.1 (hT j).1 (hx j) (e ▸ hy j)
  have inj : Function.Injective f := by
    rintro (⟨i, t⟩ | ⟨j, t⟩) (⟨i', t'⟩ | ⟨j', t'⟩) e
    · by_cases hii : i = i'
      · subst hii
        cases t <;> cases t'
        · rfl
        · exact absurd e (hab i)
        · exact absurd e.symm (hab i)
        · rfl
      · exact absurd (e ▸ memS i t) (Set.disjoint_left.1 (hdS i i' hii) (memS i t) |> fun h => by
          intro h'; exact Set.disjoint_left.1 (hdS i i' hii) (memS i t) (e ▸ memS i' t'))
    · exact absurd (memT j' t') (Set.disjoint_left.1 (hdST i j') (e ▸ memS i t))
    · exact absurd (memT j t) (Set.disjoint_left.1 (hdST i' j) (e.symm ▸ memS i' t'))
    · by_cases hjj : j = j'
      · subst hjj
        cases t <;> cases t'
        · rfl
        · exact absurd e (hxy j)
        · exact absurd e.symm (hxy j)
        · rfl
      · exact absurd (memT j' t') (Set.disjoint_left.1 (hdT j j' hjj) (e ▸ memT j t))
  have surj : Function.Surjective f := by
    intro v
    rcases S9Bs_verts_cases (hV v) with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases hi with (h | h) | h
      · exact ⟨Sum.inl (i, false), (hs i).2.1 (ha i) h⟩
      · rw [(hs i).1] at h; exact absurd h (Set.notMem_empty v)
      · exact ⟨Sum.inl (i, true), (hs i).2.2 (hb i) h⟩
    · rcases hj with (h | h) | h
      · exact ⟨Sum.inr (j, false), (ht j).2.1 (hx j) h⟩
      · rw [(ht j).1] at h; exact absurd h (Set.notMem_empty v)
      · exact ⟨Sum.inr (j, true), (ht j).2.2 (hy j) h⟩
  refine ⟨L.m, L.n, hm, hn, Equiv.ofBijective f ⟨inj, surj⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact S9B3_adj (hS i) (hs i).1 (ha i) (hb i) (hs i).2.1 (hs i).2.2
  · intro j h
    exact (S9B3_adj (hT j) (ht j).1 (hx j) (hy j) (ht j).2.1 (ht j).2.2).2 h
  · intro i k hik s t
    exact hantiS i k hik _ (memS i s) _ (memS k t)
  · intro j k hjk s t
    exact hcompT j k hjk _ (memT j s) _ (memT k t)
  · intro i j
    rcases hpar i j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨h1 _ (ha i) _ (Or.inl (hx j)), h2 _ (hb i) _ (Or.inl (hy j)), fun h => ?_, fun h => ?_⟩
      · exact h4 _ (hy j) _ (Or.inl (ha i)) h.symm
      · exact h3 _ (hx j) _ (Or.inl (hb i)) h.symm
    · right
      refine ⟨h1 _ (ha i) _ (Or.inl (hy j)), h2 _ (hb i) _ (Or.inl (hx j)), fun h => ?_, fun h => ?_⟩
      · exact h4 _ (hx j) _ (Or.inl (ha i)) h.symm
      · exact h3 _ (hy j) _ (Or.inl (hb i)) h.symm

theorem S9B3_step {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Striation V) (hL : IsStriation G L) (hV : ∀ v : V, v ∈ L.verts) (hZ : ∀ j, L.Z j = ∅)
    (i : Fin L.m) (hi : ¬ (L.C i = ∅ ∧ (L.A i).Subsingleton ∧ (L.B i).Subsingleton)) :
    IsProperTwoJoin G := by
  apply S9Bj_twojoin G L hL hZ i ∅ (fun w hw => absurd hw (Set.notMem_empty w))
    (fun w hw => absurd hw (Set.notMem_empty w)) (fun w hw => absurd hw (Set.notMem_empty w))
    (fun v hv => absurd (hV v) hv) (fun v _ hv => absurd (hV v) hv)
  right
  by_contra hc
  simp only [not_or, not_not] at hc
  exact hi ⟨Set.not_nonempty_iff_eq_empty.1 hc.1, hc.2.1, hc.2.2⟩

theorem S9B3_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) (hV : ∀ v : V, v ∈ L.verts) :
    IsDoubleSplit G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ := by
  have hLc := S9w_swap G L hL
  have hVc : ∀ v : V, v ∈ L.swap.verts := fun v => by rw [S9w_verts_swap]; exact hV v
  have hCe : (∀ i (p : List V), IsRung G (L.A i) (L.C i) (L.B i) p → p.length = 2) →
      ∀ i, L.C i = ∅ := fun h i => S9Bs_C_empty (hL.1 i) (h i)
  have hZe : (∀ j (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → q.length = 2) →
      ∀ j, L.Z j = ∅ := fun h j => S9Bs_C_empty (hL.2.1 j) (h j)
  -- the two "small" alternatives
  have finish : (∀ i, L.C i = ∅) → (∀ j, L.Z j = ∅) →
      IsDoubleSplit G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ := by
    intro hC hZ
    by_cases h1 : ∃ i, ¬ (L.C i = ∅ ∧ (L.A i).Subsingleton ∧ (L.B i).Subsingleton)
    · obtain ⟨i, hi⟩ := h1
      exact Or.inr (Or.inl (S9B3_step G L hL hV hZ i hi))
    by_cases h2 : ∃ j, ¬ (L.Z j = ∅ ∧ (L.X j).Subsingleton ∧ (L.Y j).Subsingleton)
    · obtain ⟨j, hj⟩ := h2
      exact Or.inr (Or.inr (S9B3_step Gᶜ L.swap hLc hVc hC j hj))
    simp only [not_exists, not_not] at h1 h2
    exact Or.inl (S9B3_double_split G L hL hV h1 h2)
  rcases SPGT.S9B.rungs_or_antirungs_short G hG L hL with hr | ha
  · have hC := hCe hr
    by_cases h2 : ∃ j, ¬ (L.Z j = ∅ ∧ (L.X j).Subsingleton ∧ (L.Y j).Subsingleton)
    · obtain ⟨j, hj⟩ := h2
      exact Or.inr (Or.inr (S9B3_step Gᶜ L.swap hLc hVc hC j hj))
    simp only [not_exists, not_not] at h2
    exact finish hC (fun j => (h2 j).1)
  · have hZ := hZe ha
    by_cases h1 : ∃ i, ¬ (L.C i = ∅ ∧ (L.A i).Subsingleton ∧ (L.B i).Subsingleton)
    · obtain ⟨i, hi⟩ := h1
      exact Or.inr (Or.inl (S9B3_step G L hL hV hZ i hi))
    simp only [not_exists, not_not] at h1
    exact finish (fun i => (h1 i).1) hZ

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) (hV : ∀ v : V, v ∈ L.verts) :
    IsDoubleSplit G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ :=
  S9B3_main G hG L hL hV
