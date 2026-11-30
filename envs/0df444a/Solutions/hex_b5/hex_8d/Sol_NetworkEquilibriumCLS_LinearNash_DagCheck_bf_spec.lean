-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.bf_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:17:16.020746+00:00
-- url     : https://prove2.me/submissions/662b387b-adbd-4551-b8bf-807962ce24bb

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem CK_foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (ih _) (min_le_left a x)

theorem CK_foldl_min_le (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (CK_foldl_min_le_init l _) (min_le_right a x)
    · exact ih _ hx

theorem CK_foldl_min_mem (l : List ℕ) (a : ℕ) : l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases ih (min a y) with h | h
    · rw [h]; rcases min_choice a y with h' | h'
      · left; exact h'
      · right; rw [h']; simp
    · right; exact List.mem_cons_of_mem _ h

theorem CK_bfStep_getD (d : NData) (w : ℕ → ℕ) (r : List ℕ) (v : ℕ) (hv : v < nV d) :
    (bfStep d w r).getD v 0 = ((List.range (nE d)).map fun e =>
      if eH d e = v then r.getD (eT d e) 0 + w e else r.getD v 0).foldl min (r.getD v 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [bfStep, hv])]
  simp [bfStep]

theorem CK_eT (G : Network) (e : Fin G.edges) : eT (dataOf G) e.val = (G.tail e).val := by
  simp only [eT]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_eH (G : Network) (e : Fin G.edges) : eH (dataOf G) e.val = (G.head e).val := by
  simp only [eH]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_nE (G : Network) : nE (dataOf G) = G.edges := by simp [nE, dataOf]

/-- One Bellman–Ford round: values never increase. -/
theorem CK_bfStep_le_self (G : Network) (w : ℕ → ℕ) (r : List ℕ) (v : Fin G.vertices) :
    (bfStep (dataOf G) w r).getD v.val 0 ≤ r.getD v.val 0 := by
  rw [CK_bfStep_getD _ _ _ _ v.isLt]; exact CK_foldl_min_le_init _ _

/-- One Bellman–Ford round relaxes every edge. -/
theorem CK_bfStep_edge (G : Network) (w : ℕ → ℕ) (r : List ℕ) (e : Fin G.edges) :
    (bfStep (dataOf G) w r).getD (G.head e).val 0 ≤ r.getD (G.tail e).val 0 + w e.val := by
  rw [CK_bfStep_getD _ _ _ _ (G.head e).isLt]
  apply CK_foldl_min_le
  simp only [List.mem_map, List.mem_range]
  refine ⟨e.val, by rw [CK_nE]; exact e.isLt, ?_⟩
  rw [CK_eH, CK_eT]; simp

theorem CK_isPath_iff (G : Network) (i : Fin G.players) (ps : List (Fin G.edges)) :
    IsPath G i ps ↔ (G.source i :: ps.map G.head).Nodup ∧
      (G.source i :: ps.map G.head).getLast? = some (G.sink i) ∧
      ∀ j : Fin ps.length, (G.source i :: ps.map G.head)[j.val]? = some (G.tail ps[j.val]) := by
  constructor
  · rintro ⟨vs, hnd, hlen, hhd, hlast, hj⟩
    have hvs : vs = G.source i :: ps.map G.head := by
      apply List.ext_getElem?
      intro n
      cases n with
      | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
      | succ n =>
        by_cases hn : n < ps.length
        · rw [(hj ⟨n, hn⟩).2]; simp [hn]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    subst hvs
    exact ⟨hnd, hlast, fun j => (hj j).1⟩
  · rintro ⟨hnd, hlast, hj⟩
    refine ⟨_, hnd, by simp, by simp, hlast, fun j => ⟨hj j, ?_⟩⟩
    simp

theorem CK_bf_upper (G : Network) (w : ℕ → ℕ) (M : ℕ) (s : Fin G.vertices) (ps : List (Fin G.edges))
    (hj : ∀ j : Fin ps.length, (s :: ps.map G.head)[j.val]? = some (G.tail ps[j.val])) :
    ∀ n j (hjl : j ≤ ps.length), j ≤ n →
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        ((s :: ps.map G.head)[j]'(by simp; omega)).val 0 ≤ ((ps.take j).map fun e => w e.val).sum := by
  intro n
  induction n with
  | zero =>
    intro j hjl hjn
    have : j = 0 := by omega
    subst this
    simp only [Function.iterate_zero, id, List.getElem_cons_zero, List.take_zero, List.map_nil,
      List.sum_nil, nonpos_iff_eq_zero]
    rw [List.getD_eq_getElem _ _ (by simp [nV, dataOf])]
    simp
  | succ n ih =>
    intro j hjl hjn
    rw [Function.iterate_succ_apply']
    cases j with
    | zero =>
      refine le_trans (CK_bfStep_le_self G w _ _) ?_
      exact ih 0 hjl (Nat.zero_le _)
    | succ l =>
      have hl : l < ps.length := by omega
      simp only [List.getElem_cons_succ, List.getElem_map]
      refine le_trans (CK_bfStep_edge G w _ ps[l]) ?_
      have ht := hj ⟨l, hl⟩
      simp only at ht
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at ht
      have := ih l (by omega) (by omega)
      rw [ht] at this
      rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hl]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      omega

/-- An increasing walk from `s` to `v`. -/
def CKWalk (G : Network) (o : Fin G.vertices → ℕ) (s v : Fin G.vertices) (ps : List (Fin G.edges)) :
    Prop :=
  (∀ j : Fin ps.length, (s :: ps.map G.head)[j.val]? = some (G.tail ps[j.val])) ∧
    (s :: ps.map G.head).getLast? = some v ∧
    (s :: ps.map G.head).Pairwise (fun a b => o a < o b) ∧
    (∀ a ∈ (s :: ps.map G.head), o a ≤ o v)

theorem CK_walk_nil (G : Network) (o : Fin G.vertices → ℕ) (s : Fin G.vertices) :
    CKWalk G o s s [] := by
  refine ⟨fun j => absurd j.isLt (by simp), by simp, by simp, by simp⟩

theorem CK_walk_snoc (G : Network) (o : Fin G.vertices → ℕ) (ho : ∀ e, o (G.tail e) < o (G.head e))
    (s t : Fin G.vertices) (ps : List (Fin G.edges)) (hw : CKWalk G o s t ps) (e : Fin G.edges)
    (he : G.tail e = t) : CKWalk G o s (G.head e) (ps ++ [e]) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hvs : (s :: (ps ++ [e]).map G.head) = (s :: ps.map G.head) ++ [G.head e] := by simp
  rw [CKWalk, hvs]
  have hto : o t < o (G.head e) := he ▸ ho e
  refine ⟨?_, List.getLast?_concat, ?_, ?_⟩
  · rintro ⟨j, hjlt⟩
    by_cases hj : j < ps.length
    · rw [List.getElem?_append_left (by simp; omega)]
      have := h1 ⟨j, hj⟩
      simp only at this
      simp only
      rw [this, List.getElem_append_left hj]
    · have hj' : j = ps.length := by simp at hjlt; omega
      subst hj'
      simp only
      rw [List.getElem?_append_left (by simp)]
      have : (s :: ps.map G.head)[ps.length]? = some t := by
        rw [List.getLast?_eq_getElem?] at h2; simpa using h2
      rw [this]
      simp [he]
  · rw [List.pairwise_append]
    refine ⟨h3, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    exact lt_of_le_of_lt (h4 a ha) hto
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact le_of_lt (lt_of_le_of_lt (h4 a ha) hto)
    · simp at ha; rw [ha]

theorem CK_walk_isPath (G : Network) (o : Fin G.vertices → ℕ) (i : Fin G.players)
    (ps : List (Fin G.edges)) (hw : CKWalk G o (G.source i) (G.sink i) ps) : IsPath G i ps := by
  obtain ⟨h1, h2, h3, -⟩ := hw
  rw [CK_isPath_iff]
  exact ⟨h3.imp (fun h hc => by rw [hc] at h; exact lt_irrefl _ h), h2, h1⟩

theorem CK_bf_lower (G : Network) (o : Fin G.vertices → ℕ) (ho : ∀ e, o (G.tail e) < o (G.head e))
    (w : ℕ → ℕ) (M : ℕ) (s : Fin G.vertices) :
    ∀ n (v : Fin G.vertices),
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        v.val 0 < M →
      ∃ ps, CKWalk G o s v ps ∧ (ps.map fun e => w e.val).sum ≤
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        v.val 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id] at hv ⊢
    rw [List.getD_eq_getElem _ _ (by simp [nV, dataOf])] at hv ⊢
    simp only [List.getElem_map, List.getElem_range] at hv ⊢
    split_ifs at hv ⊢ with hvs
    · have : v = s := Fin.ext hvs
      subst this
      exact ⟨[], CK_walk_nil G o v, by simp⟩
    · exact absurd hv (lt_irrefl _)
  | succ n ih =>
    intro v hv
    set r := (bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)
    rw [Function.iterate_succ_apply'] at hv ⊢
    rw [CK_bfStep_getD _ _ _ _ v.isLt] at hv ⊢
    rcases CK_foldl_min_mem ((List.range (nE (dataOf G))).map fun e =>
      if eH (dataOf G) e = v.val then r.getD (eT (dataOf G) e) 0 + w e else r.getD v.val 0)
      (r.getD v.val 0) with h | h
    · rw [h] at hv ⊢; exact ih v hv
    · simp only [List.mem_map, List.mem_range] at h
      obtain ⟨e, he, hval⟩ := h
      rw [← hval] at hv ⊢
      split_ifs at hv ⊢ with hev
      · rw [CK_nE] at he
        have hT := CK_eT G ⟨e, he⟩
        have hH := CK_eH G ⟨e, he⟩
        simp only at hT hH
        rw [hT] at hv ⊢
        obtain ⟨ps, hw, hsum⟩ := ih (G.tail ⟨e, he⟩) (by omega)
        have hv' : G.head ⟨e, he⟩ = v := Fin.ext (by rw [← hH]; exact hev)
        refine ⟨ps ++ [⟨e, he⟩], ?_, ?_⟩
        · rw [← hv']; exact CK_walk_snoc G o ho s _ ps hw ⟨e, he⟩ rfl
        · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero]
          omega
      · exact ih v hv

theorem solution (G : Network) (hD : NetworkDAG G) (w : ℕ → ℕ) (M dflt : ℕ)
    (i : Fin G.players) :
    (∀ es : List (Fin G.edges), IsPath G i es →
      (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt ≤
        (es.map fun e => w e.val).sum) ∧
    ((bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt < M →
      ∃ es : List (Fin G.edges), IsPath G i es ∧
        (es.map fun e => w e.val).sum ≤ (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt) := by
  obtain ⟨o, ho⟩ := hD
  have hlen : ∀ n, ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map
      fun v => if v = (G.source i).val then 0 else M)).length = G.vertices := by
    intro n; cases n with
    | zero => simp [nV, dataOf]
    | succ n => rw [Function.iterate_succ_apply']; simp [bfStep, nV, dataOf]
  have hdf : (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt =
      (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val 0 := by
    unfold bf
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact (G.sink i).isLt),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact (G.sink i).isLt)]
  rw [hdf]
  constructor
  · intro es hes
    obtain ⟨hnd, hlast, hj⟩ := (CK_isPath_iff G i es).1 hes
    have hle : es.length ≤ G.vertices := by
      have := hnd.length_le_card
      simp only [Fintype.card_fin, List.length_cons, List.length_map] at this
      omega
    have := CK_bf_upper G w M (G.source i) es hj (nV (dataOf G)) es.length le_rfl hle
    have hl : (G.source i :: es.map G.head)[es.length]'(by simp) = G.sink i := by
      rw [List.getLast?_eq_getElem?] at hlast
      simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at hlast
      rw [List.getElem?_eq_getElem (by simp)] at hlast
      exact Option.some.inj hlast
    rw [hl, List.take_length] at this
    exact this
  · intro hlt
    obtain ⟨ps, hw, hsum⟩ := CK_bf_lower G o ho w M (G.source i) (nV (dataOf G)) (G.sink i) hlt
    exact ⟨ps, CK_walk_isPath G o i ps hw, hsum⟩
