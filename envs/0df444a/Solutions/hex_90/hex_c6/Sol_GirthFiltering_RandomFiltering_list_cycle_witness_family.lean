-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.list_cycle_witness_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:11:39.779912+00:00
-- url     : https://prove2.me/submissions/fd23521e-c049-4fcd-be48-d235bafa4a79

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
open scoped ENNReal

namespace WitnessAux
open GirthFiltering.RandomFiltering

variable {L : List ActiveEdge}

def flipT (t : Fin L.length × Bool) : Fin L.length × Bool := (t.1, !t.2)

lemma src_not (e : ActiveEdge) (d : Bool) : e.src (!d) = e.dst d := by
  cases d <;> rfl
lemma dst_not (e : ActiveEdge) (d : Bool) : e.dst (!d) = e.src d := by
  cases d <;> rfl

lemma walk_append : ∀ (a : ℕ) (ts : List (Fin L.length × Bool)) (b c : ℕ)
    (us : List (Fin L.length × Bool)),
    IsListWalk L a ts b → IsListWalk L b us c → IsListWalk L a (ts ++ us) c
  | a, [], b, c, us, h1, h2 => by
      have : a = b := h1
      subst this; simpa using h2
  | a, t :: ts, b, c, us, h1, h2 => by
      obtain ⟨h, h'⟩ := h1
      exact ⟨h, walk_append _ ts b c us h' h2⟩

lemma walk_reverse : ∀ (a : ℕ) (ts : List (Fin L.length × Bool)) (b : ℕ),
    IsListWalk L a ts b → IsListWalk L b (ts.reverse.map flipT) a
  | a, [], b, h => by
      have : a = b := h
      subst this; exact rfl
  | a, t :: ts, b, h => by
      obtain ⟨h1, h2⟩ := h
      have ih := walk_reverse _ ts b h2
      rw [List.reverse_cons, List.map_append]
      refine walk_append _ _ _ _ _ ih ?_
      refine ⟨?_, ?_⟩
      · simp [flipT, src_not]
      · show (L.get t.1).dst (!t.2) = a
        rw [dst_not]; exact h1

def wt (L : List ActiveEdge) (S : Finset (Fin L.length)) : ℝ := ∑ i ∈ S, (L.get i).weight

def ShortPath (L : List ActiveEdge) (g : ℝ) (a b : ℕ) (S : Finset (Fin L.length)) : Prop :=
  ∃ ts : List (Fin L.length × Bool), IsListWalk L a ts b ∧ (ts.map Prod.fst).Nodup ∧
    S = (ts.map Prod.fst).toFinset ∧ wt L S < g / 2

lemma wt_nonneg (hw : ∀ e ∈ L, 0 ≤ e.weight) (S : Finset (Fin L.length)) : 0 ≤ wt L S :=
  Finset.sum_nonneg (fun i _ => hw _ (List.get_mem _ _))

lemma wt_union_le (hw : ∀ e ∈ L, 0 ≤ e.weight) (S T : Finset (Fin L.length)) :
    wt L (S ∪ T) ≤ wt L S + wt L T := by
  classical
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => (L.get i).weight)
  have h2 := wt_nonneg hw (S ∩ T)
  unfold wt at *
  linarith

lemma cycle_weight_le (hw : ∀ e ∈ L, 0 ≤ e.weight) (C : ListCycle L)
    (T : Finset (Fin L.length)) (hT : ∀ j, C.edge j ∈ T) :
    listWeight (cycleEdges C) ≤ wt L T := by
  classical
  have h1 : listWeight (cycleEdges C) = ∑ j : Fin C.length, (L.get (C.edge j)).weight := by
    simp [listWeight, cycleEdges, List.map_ofFn, List.sum_ofFn]
  rw [h1]
  have h2 : ∑ j : Fin C.length, (L.get (C.edge j)).weight =
      ∑ i ∈ Finset.univ.image C.edge, (L.get i).weight := by
    rw [Finset.sum_image (fun x _ y _ h => C.edges_distinct h)]
  rw [h2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    exact hT j
  · intro i _ _; exact hw _ (List.get_mem _ _)

lemma short_unique_aux (hw : ∀ e ∈ L, 0 ≤ e.weight) {g : ℝ}
    (hg : ∀ C : ListCycle L, g ≤ listWeight (cycleEdges C)) {a b : ℕ}
    {S S' : Finset (Fin L.length)} (h : ShortPath L g a b S) (h' : ShortPath L g a b S')
    (i : Fin L.length) (hi : i ∈ S) (hi' : i ∉ S') : False := by
  classical
  obtain ⟨ts, hts, hnd, rfl, hwt⟩ := h
  obtain ⟨ts', hts', hnd', rfl, hwt'⟩ := h'
  have hW := walk_append _ _ _ _ _ hts (walk_reverse _ _ _ hts')
  have hmap : (ts ++ ts'.reverse.map flipT).map Prod.fst =
      ts.map Prod.fst ++ (ts'.map Prod.fst).reverse := by
    simp [List.map_reverse, flipT, Function.comp_def]
  have hcount : ((ts ++ ts'.reverse.map flipT).map Prod.fst).count i = 1 := by
    rw [hmap, List.count_append, List.count_reverse,
      List.count_eq_one_of_mem hnd (List.mem_toFinset.mp hi),
      List.count_eq_zero_of_not_mem (fun hm => hi' (List.mem_toFinset.mpr hm))]
  obtain ⟨C, -, hC⟩ := listGraph_api.1 L a _ i hW hcount
  have hle := cycle_weight_le hw C ((ts.map Prod.fst).toFinset ∪ (ts'.map Prod.fst).toFinset)
    (by
      intro j
      have := hC j
      rw [hmap, List.mem_append, List.mem_reverse] at this
      rcases this with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have := wt_union_le hw ((ts.map Prod.fst).toFinset) ((ts'.map Prod.fst).toFinset)
  have := hg C
  linarith

lemma short_unique (hw : ∀ e ∈ L, 0 ≤ e.weight) {g : ℝ}
    (hg : ∀ C : ListCycle L, g ≤ listWeight (cycleEdges C)) {a b : ℕ}
    {S S' : Finset (Fin L.length)} (h : ShortPath L g a b S) (h' : ShortPath L g a b S') :
    S = S' := by
  ext i
  constructor
  · intro hi; by_contra hi'; exact short_unique_aux hw hg h h' i hi hi'
  · intro hi; by_contra hi'; exact short_unique_aux hw hg h' h i hi hi'

noncomputable def SP (L : List ActiveEdge) (g : ℝ) (a b : ℕ) : Finset (Fin L.length) := by
  classical
  exact if h : ∃ S, ShortPath L g a b S then h.choose else ∅

lemma SP_eq (hw : ∀ e ∈ L, 0 ≤ e.weight) {g : ℝ}
    (hg : ∀ C : ListCycle L, g ≤ listWeight (cycleEdges C)) {a b : ℕ}
    {S : Finset (Fin L.length)} (h : ShortPath L g a b S) : SP L g a b = S := by
  classical
  have hex : ∃ S, ShortPath L g a b S := ⟨S, h⟩
  unfold SP
  rw [dif_pos hex]
  exact short_unique hw hg hex.choose_spec h

noncomputable def S1 (L : List ActiveEdge) (g : ℝ) (x : ℕ × (Fin L.length × Bool)) :
    Finset (Fin L.length) := by
  classical
  exact SP L g x.1 ((L.get x.2.1).src x.2.2) ∪ {x.2.1}

noncomputable def S2 (L : List ActiveEdge) (g : ℝ)
    (x : ℕ × ((Fin L.length × Bool) × (Fin L.length × Bool))) : Finset (Fin L.length) := by
  classical
  exact SP L g x.1 ((L.get x.2.1.1).src x.2.1.2) ∪ {x.2.1.1} ∪
    SP L g ((L.get x.2.1.1).dst x.2.1.2) ((L.get x.2.2.1).src x.2.2.2) ∪ {x.2.2.1}

/-! Cycle bookkeeping, indices taken modulo the length. -/
section cyc
variable (C : ListCycle L)

def fi (j : ℕ) : Fin C.length := ⟨j % C.length, Nat.mod_lt _ C.positive⟩
def eN (j : ℕ) : Fin L.length := C.edge (fi C j)
def vv (j : ℕ) : ℕ := C.vertex (fi C j)
def dN (j : ℕ) : Bool :=
  decide ((L.get (eN C j)).u = vv C j ∧ (L.get (eN C j)).v = vv C (j + 1))
def stpN (j : ℕ) : Fin L.length × Bool := (eN C j, dN C j)
def wN (j : ℕ) : ℝ := (L.get (eN C j)).weight
def WN (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, wN C i
def EN (a l : ℕ) : Finset (Fin L.length) := (Finset.Ico a (a + l)).image (eN C)

lemma joins_vv (j : ℕ) : (L.get (eN C j)).Joins (vv C j) (vv C (j + 1)) := by
  have h := C.incident (fi C j)
  have he : (⟨((fi C j).val + 1) % C.length, Nat.mod_lt _ C.positive⟩ : Fin C.length) =
      fi C (j + 1) := by
    apply Fin.ext; simp [fi]
  rw [he] at h
  exact h

lemma src_stp (j : ℕ) : (L.get (stpN C j).1).src (stpN C j).2 = vv C j := by
  have h := joins_vv C j
  simp only [stpN, dN, ActiveEdge.src, decide_eq_true_eq]
  split_ifs with hc
  · exact hc.1
  · exact (h.resolve_left hc).1

lemma dst_stp (j : ℕ) : (L.get (stpN C j).1).dst (stpN C j).2 = vv C (j + 1) := by
  have h := joins_vv C j
  simp only [stpN, dN, ActiveEdge.dst, decide_eq_true_eq]
  split_ifs with hc
  · exact hc.2
  · exact (h.resolve_left hc).2

lemma walk_arc : ∀ (l a : ℕ),
    IsListWalk L (vv C a) ((List.range' a l).map (stpN C)) (vv C (a + l))
  | 0, a => by simp [IsListWalk]
  | l + 1, a => by
      rw [List.range'_succ, List.map_cons]
      refine ⟨src_stp C a, ?_⟩
      rw [dst_stp]
      have := walk_arc l (a + 1)
      rwa [show a + 1 + l = a + (l + 1) by omega] at this

lemma eN_inj {x y : ℕ} (hx : x < C.length) (hy : y < C.length) (h : eN C x = eN C y) :
    x = y := by
  have := C.edges_distinct h
  have := congrArg Fin.val this
  simp [fi, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact this

lemma arc_fst (a l : ℕ) :
    ((List.range' a l).map (stpN C)).map Prod.fst = (List.range' a l).map (eN C) := by
  simp [List.map_map, Function.comp_def, stpN]

lemma arc_nodup (a l : ℕ) (h : a + l ≤ C.length) :
    (((List.range' a l).map (stpN C)).map Prod.fst).Nodup := by
  rw [arc_fst]
  refine List.Nodup.map_on ?_ List.nodup_range'
  intro x hx y hy hxy
  simp only [List.mem_range'_1] at hx hy
  exact eN_inj C (by omega) (by omega) hxy

lemma arc_finset (a l : ℕ) :
    (((List.range' a l).map (stpN C)).map Prod.fst).toFinset = EN C a l := by
  classical
  rw [arc_fst]
  ext x
  simp [EN, List.mem_range'_1]

lemma wt_EN (a l : ℕ) (h : a + l ≤ C.length) : wt L (EN C a l) = WN C (a + l) - WN C a := by
  classical
  unfold wt EN WN
  rw [Finset.sum_image (fun x hx y hy hxy => by
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
    exact eN_inj C (by omega) (by omega) hxy)]
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  rfl

lemma EN_union (a l l' : ℕ) : EN C a l ∪ EN C (a + l) l' = EN C a (l + l') := by
  classical
  unfold EN
  rw [← Finset.image_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
    show a + l + l' = a + (l + l') by omega]

lemma EN_one (a : ℕ) : EN C a 1 = {eN C a} := by
  classical
  simp [EN, Nat.Ico_succ_singleton]

lemma WN_total : WN C C.length = listWeight (cycleEdges C) := by
  have h1 : listWeight (cycleEdges C) = ∑ j : Fin C.length, (L.get (C.edge j)).weight := by
    simp [listWeight, cycleEdges, List.map_ofFn, List.sum_ofFn]
  rw [h1, WN, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have : fi C j.val = j := by apply Fin.ext; simp [fi, Nat.mod_eq_of_lt j.isLt]
  simp [wN, eN, this]

lemma WN_zero : WN C 0 = 0 := by simp [WN]

lemma short_arc {g : ℝ} (a l : ℕ) (h : a + l ≤ C.length) (hw : WN C (a + l) - WN C a < g / 2) :
    ShortPath L g (vv C a) (vv C (a + l)) (EN C a l) :=
  ⟨_, walk_arc C l a, arc_nodup C a l h, (arc_finset C a l).symm, by rw [wt_EN C a l h]; exact hw⟩

lemma EN_mem (a l : ℕ) : ∀ i ∈ EN C a l, ∃ j, C.edge j = i := by
  intro i hi
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨fi C x, rfl⟩

lemma vv_mem (j : ℕ) : vv C j ∈ listVertices L := by
  have h := joins_vv C j
  simp only [listVertices, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_map]
  rcases h with h | h
  · exact Or.inl ⟨_, List.get_mem _ _, h.1⟩
  · exact Or.inr ⟨_, List.get_mem _ _, h.1⟩

end cyc

end WitnessAux

open GirthFiltering.RandomFiltering WitnessAux in
theorem solution (L : List ActiveEdge)
    (hpos : ∀ e ∈ L, 0 < e.weight) (g : ℝ) (hg : 0 < g)
    (hgirth : ∀ C : ListCycle L, g ≤ listWeight (cycleEdges C)) :
    ∃ K : Finset (Finset (Fin L.length)),
      (K.card : ℝ) ≤ 2 * (L.length : ℝ) * ((listVertices L).card : ℝ) * (2 * (L.length : ℝ) + 1) ∧
      (∀ S ∈ K, g ≤ ∑ i ∈ S, (L.get i).weight) ∧
      ∀ C : ListCycle L, ∃ S ∈ K, ∀ i ∈ S, ∃ j, C.edge j = i := by
  classical
  have hw : ∀ e ∈ L, 0 ≤ e.weight := fun e he => (hpos e he).le
  set V := listVertices L
  let K1 := ((V ×ˢ (Finset.univ : Finset (Fin L.length × Bool))).image (S1 L g)).filter
    (fun S => g ≤ wt L S)
  let K2 := ((V ×ˢ (Finset.univ : Finset ((Fin L.length × Bool) × (Fin L.length × Bool)))).image
    (S2 L g)).filter (fun S => g ≤ wt L S)
  refine ⟨K1 ∪ K2, ?_, ?_, ?_⟩
  · have hc1 : K1.card ≤ V.card * (2 * L.length) := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      simp [Finset.card_product, Finset.card_univ, Fintype.card_prod, mul_comm]
    have hc2 : K2.card ≤ V.card * ((2 * L.length) * (2 * L.length)) := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      simp [Finset.card_product, Finset.card_univ, Fintype.card_prod, mul_comm]
    have hc := (Finset.card_union_le K1 K2).trans (Nat.add_le_add hc1 hc2)
    have hc' : ((K1 ∪ K2).card : ℝ) ≤ (V.card : ℝ) * (2 * L.length) +
        (V.card : ℝ) * ((2 * L.length) * (2 * L.length)) := by exact_mod_cast hc
    nlinarith [hc']
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  · intro C
    have hk := C.positive
    have hWk : g ≤ WN C C.length := by rw [WN_total]; exact hgirth C
    -- first segment
    set p1 := Nat.findGreatest (fun j => WN C j < g / 2) C.length with hp1
    have hp1s : WN C p1 < g / 2 :=
      Nat.findGreatest_spec (P := fun j => WN C j < g / 2) (Nat.zero_le _)
        (by rw [WN_zero]; linarith)
    have hp1le : p1 ≤ C.length := Nat.findGreatest_le _
    have hp1lt : p1 < C.length := by
      rcases lt_or_eq_of_le hp1le with h | h
      · exact h
      · rw [h] at hp1s; linarith
    have hp1max : ¬ WN C (p1 + 1) < g / 2 :=
      Nat.findGreatest_is_greatest (P := fun j => WN C j < g / 2) (Nat.lt_succ_self _) hp1lt
    have hP1 : ShortPath L g (vv C 0) (vv C (0 + p1)) (EN C 0 p1) :=
      short_arc C 0 p1 (by omega) (by rw [WN_zero, zero_add]; linarith)
    rw [zero_add] at hP1
    have hSP1 : SP L g (vv C 0) ((L.get (stpN C p1).1).src (stpN C p1).2) = EN C 0 p1 := by
      rw [src_stp]; exact SP_eq hw hgirth hP1
    have hE1 : EN C 0 p1 ∪ {eN C p1} = EN C 0 (p1 + 1) := by
      simpa [EN_one] using EN_union C 0 p1 1
    by_cases hA : g ≤ WN C (p1 + 1)
    · -- one segment suffices
      refine ⟨S1 L g (vv C 0, stpN C p1), Finset.mem_union_left _ ?_, ?_⟩
      · have hS : S1 L g (vv C 0, stpN C p1) = EN C 0 (p1 + 1) := by
          simp only [S1]; rw [hSP1]; exact hE1
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(vv C 0, stpN C p1), ?_, rfl⟩, ?_⟩
        · exact Finset.mem_product.mpr ⟨vv_mem C 0, Finset.mem_univ _⟩
        · rw [hS, wt_EN C 0 (p1 + 1) (by omega), WN_zero, zero_add]; linarith
      · have hS : S1 L g (vv C 0, stpN C p1) = EN C 0 (p1 + 1) := by
          simp only [S1]; rw [hSP1]; exact hE1
        rw [hS]; exact EN_mem C _ _
    · push_neg at hA
      have hp1k : p1 + 1 < C.length := by
        rcases lt_or_eq_of_le (show p1 + 1 ≤ C.length by omega) with h | h
        · exact h
        · rw [h] at hA; linarith
      set B := C.length - 1 - (p1 + 1) with hB
      set l2 := Nat.findGreatest (fun j => WN C (p1 + 1 + j) - WN C (p1 + 1) < g / 2) B with hl2
      have hl2s : WN C (p1 + 1 + l2) - WN C (p1 + 1) < g / 2 :=
        Nat.findGreatest_spec (P := fun j => WN C (p1 + 1 + j) - WN C (p1 + 1) < g / 2)
          (Nat.zero_le _) (by simp; linarith)
      have hl2le : l2 ≤ B := Nat.findGreatest_le _
      set p2 := p1 + 1 + l2 with hp2
      have hp2k : p2 + 1 ≤ C.length := by omega
      have hB2 : g ≤ WN C (p2 + 1) := by
        rcases lt_or_eq_of_le hl2le with h | h
        · have hm : ¬ WN C (p1 + 1 + (l2 + 1)) - WN C (p1 + 1) < g / 2 :=
            Nat.findGreatest_is_greatest
              (P := fun j => WN C (p1 + 1 + j) - WN C (p1 + 1) < g / 2) (Nat.lt_succ_self _)
              (by omega)
          rw [show p1 + 1 + (l2 + 1) = p2 + 1 by omega] at hm
          push_neg at hp1max hm
          linarith
        · rw [show p2 + 1 = C.length by omega]; exact hWk
      have hP2 : ShortPath L g (vv C (p1 + 1)) (vv C p2) (EN C (p1 + 1) l2) :=
        short_arc C (p1 + 1) l2 (by omega) hl2s
      have hSP2 : SP L g ((L.get (stpN C p1).1).dst (stpN C p1).2)
          ((L.get (stpN C p2).1).src (stpN C p2).2) = EN C (p1 + 1) l2 := by
        rw [src_stp, dst_stp]; exact SP_eq hw hgirth hP2
      have hS : S2 L g (vv C 0, (stpN C p1, stpN C p2)) = EN C 0 (p2 + 1) := by
        simp only [S2]
        rw [hSP1, hSP2]
        show EN C 0 p1 ∪ {eN C p1} ∪ EN C (p1 + 1) l2 ∪ {eN C p2} = EN C 0 (p2 + 1)
        rw [hE1]
        have h2 := EN_union C 0 (p1 + 1) l2
        simp only [zero_add] at h2
        rw [h2]
        simpa [EN_one] using EN_union C 0 (p1 + 1 + l2) 1
      refine ⟨S2 L g (vv C 0, (stpN C p1, stpN C p2)), Finset.mem_union_right _ ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, ?_, rfl⟩, ?_⟩
        · exact Finset.mem_product.mpr ⟨vv_mem C 0, Finset.mem_univ _⟩
        · rw [hS, wt_EN C 0 (p2 + 1) (by omega), WN_zero, zero_add]; linarith
      · rw [hS]; exact EN_mem C _ _
