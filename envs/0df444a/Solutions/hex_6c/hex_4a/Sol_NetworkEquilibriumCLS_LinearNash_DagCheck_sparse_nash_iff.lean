-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.sparse_nash_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:28:13.43745+00:00
-- url     : https://prove2.me/submissions/053eefdb-b8e8-4772-802c-88ae40377ec8

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck
import Theorems.hex_cd.hex_7f.Thm_NetworkEquilibriumCLS_LinearNash_network_expected_payoff

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem CK_foldl_add (l : List (List ℕ × ℚ)) (f : List ℕ × ℚ → ℝ) (c : ℝ) :
    l.foldl (fun s en => s + f en) c = c + (l.map f).sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

theorem CK_isPath_nodup (G : Network) (i : Fin G.players) (es : List (Fin G.edges))
    (h : IsPath G i es) : es.Nodup := by
  obtain ⟨vs, hnd, hlen, hhd, -, hj⟩ := h
  have hvs : vs = G.source i :: es.map G.head := by
    apply List.ext_getElem?
    intro n
    cases n with
    | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
    | succ n =>
      by_cases hn : n < es.length
      · rw [(hj ⟨n, hn⟩).2]; simp [hn]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hvs] at hnd
  exact (List.nodup_cons.1 hnd).2.of_map _

/-- The path action of a valid entry. -/
theorem CK_feasible (G : Network) (i : Fin G.players) (l : List ℕ) (h : PathListValid G i l) :
    FeasibleEdges G i (listEdgeSet G l) := by
  obtain ⟨ps, rfl, hp⟩ := h
  refine ⟨ps, hp, ?_⟩
  ext e; simp only [listEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
    List.mem_toFinset]
  constructor
  · intro h; exact ⟨e, h, rfl⟩
  · rintro ⟨b, hb, he⟩; exact (Fin.ext he) ▸ hb

theorem CK_sparse_val (G : Network) (a : SparseAnswer G) (i : Fin G.players) (P : PathAction G i) :
    sparseProfile G a i P = ((a i).map fun en => if listEdgeSet G en.1 = P.val then (en.2 : ℝ) else 0).sum := by
  unfold sparseProfile
  rw [CK_foldl_add, zero_add]
  induction a i with
  | nil => simp
  | cons x l ih =>
    by_cases hx : listEdgeSet G x.1 = P.val
    · simp [hx, ih]
    · simp [hx, ih]

/-- Exchange: summing a function against the sparse profile. -/
theorem CK_exchange (G : Network) (i : Fin G.players) (l : List (List ℕ × ℚ))
    (hl : ∀ en ∈ l, PathListValid G i en.1) (g : PathAction G i → ℝ) :
    ∑ P : PathAction G i, ((l.map fun en => if listEdgeSet G en.1 = P.val then (en.2 : ℝ) else 0).sum) * g P =
      (l.attach.map fun en => (en.1.2 : ℝ) * g ⟨listEdgeSet G en.1.1, CK_feasible G i _ (hl _ en.2)⟩).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, List.attach_cons,
      List.map_map]
    rw [ih (fun en hen => hl en (List.mem_cons_of_mem _ hen))]
    congr 1
    · have : ∀ P : PathAction G i, (if listEdgeSet G x.1 = P.val then (x.2 : ℝ) else 0) * g P =
          if P = ⟨listEdgeSet G x.1, CK_feasible G i _ (hl x (by simp))⟩ then (x.2 : ℝ) * g P else 0 := by
        intro P
        by_cases h : listEdgeSet G x.1 = P.val
        · rw [if_pos h, if_pos (Subtype.ext h.symm)]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h'])), zero_mul]
      rw [Finset.sum_congr rfl (fun P _ => this P), Finset.sum_ite_eq']
      simp

theorem CK_exchange' (G : Network) (i : Fin G.players) (l : List (List ℕ × ℚ))
    (hl : ∀ en ∈ l, PathListValid G i en.1) (g : Finset (Fin G.edges) → ℝ) :
    ∑ P : PathAction G i, ((l.map fun en => if listEdgeSet G en.1 = P.val then (en.2 : ℝ) else 0).sum) * g P.val =
      (l.map fun en => (en.2 : ℝ) * g (listEdgeSet G en.1)).sum :=
  (CK_exchange G i l hl (fun P => g P.val)).trans
    (congrArg List.sum (List.attach_map_val (f := fun en : List ℕ × ℚ => (en.2 : ℝ) * g (listEdgeSet G en.1))))

theorem CK_eA_val (G : Network) (e : Fin G.edges) : eA (dataOf G) e.val = G.alpha e := by
  simp only [eA]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_attach_sum (l : List (List ℕ × ℚ)) (P : List ℕ × ℚ → Prop) (hl : ∀ en ∈ l, P en)
    (F : ∀ en, P en → ℝ) (f : List ℕ × ℚ → ℝ) (hF : ∀ en h, F en h = f en) :
    (l.attach.map fun en => F en.1 (hl _ en.2)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    rw [hF]
    congr 1
    have := ih (fun en hen => hl en (List.mem_cons_of_mem _ hen))
    rw [← this]
    simp [Function.comp_def]

theorem CK_mixed (G : Network) (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1) :
    AGT.IsMixedProfile (sparseProfile G a) := by
  intro i
  refine ⟨fun P => ?_, ?_⟩
  · rw [CK_sparse_val]
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨en, hen, rfl⟩ := hx
    split_ifs
    · exact_mod_cast ((ha i).1 en hen).2
    · exact le_rfl
  · have := CK_exchange G i (a i) (fun en hen => ((ha i).1 en hen).1) (fun _ => 1)
    simp only [mul_one] at this
    simp only [CK_sparse_val]
    rw [this, List.attach_map_val (f := fun en : List ℕ × ℚ => (en.2 : ℝ))]
    have h1 := (ha i).2
    have : (((a i).map Prod.snd).sum : ℝ) = 1 := by exact_mod_cast h1
    rw [← this, Rat.cast_list_sum, List.map_map]
    rfl

theorem CK_mem_listEdgeSet (G : Network) (l : List ℕ) (e : Fin G.edges) :
    e ∈ listEdgeSet G l ↔ e.val ∈ l := by simp [listEdgeSet]

theorem CK_listEdgeSet_eq (G : Network) (ps : List (Fin G.edges)) :
    listEdgeSet G (ps.map Fin.val) = ps.toFinset := by
  ext e; rw [CK_mem_listEdgeSet, List.mem_toFinset]
  constructor
  · intro h; obtain ⟨b, hb, he⟩ := List.mem_map.1 h; exact (Fin.ext he) ▸ hb
  · intro h; exact List.mem_map.2 ⟨e, h, rfl⟩

theorem solution (G : Network) (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1) :
    NetworkNash G (sparseProfile G a) ↔
      ∀ (i : Fin G.players) (es : List (Fin G.edges)), IsPath G i es →
        ((a i).map fun en => en.2 * (en.1.map fun e => eA (dataOf G) e *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)).sum).sum ≤
        (es.map fun e => eA (dataOf G) e.val *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum := by
  set σ := sparseProfile G a with hσdef
  have hσ : AGT.IsMixedProfile σ := CK_mixed G a ha
  set Wq : Fin G.players → ℕ → ℚ := fun i e => eA (dataOf G) e *
    (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum) with hWq
  have hvalid : ∀ i, ∀ en ∈ a i, PathListValid G i en.1 := fun i en hen => ((ha i).1 en hen).1
  -- edge usage probabilities
  have hμ : ∀ (j : Fin G.players) (e : Fin G.edges),
      (∑ Q : PathAction G j, if e ∈ Q.val then σ j Q else 0) =
        ((((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum : ℚ) : ℝ) := by
    intro j e
    have h1 : (∑ Q : PathAction G j, if e ∈ Q.val then σ j Q else 0) =
        ∑ Q : PathAction G j, σ j Q * (if e ∈ Q.val then 1 else 0) := by
      apply Finset.sum_congr rfl; intro Q _; split_ifs <;> ring
    rw [h1]
    simp only [hσdef, CK_sparse_val]
    rw [CK_exchange' G j (a j) (hvalid j) (fun S => if e ∈ S then 1 else 0)]
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro en _
    simp only [Function.comp, CK_mem_listEdgeSet]
    split_ifs <;> simp
  -- cost of a path action
  have hcost : ∀ (i : Fin G.players) (P : Finset (Fin G.edges)),
      (∑ e ∈ P, (G.alpha e : ℝ) * (1 + ∑ j ∈ Finset.univ.erase i, ∑ Q : PathAction G j,
        if e ∈ Q.val then σ j Q else 0)) = ∑ e ∈ P, ((Wq i e.val : ℚ) : ℝ) := by
    intro i P
    apply Finset.sum_congr rfl
    intro e _
    simp only [hWq, CK_eA_val, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sum]
    congr 2
    apply Finset.sum_congr rfl; intro j _; exact hμ j e
  have hlist : ∀ (i : Fin G.players) (ps : List (Fin G.edges)), ps.Nodup →
      ∑ e ∈ ps.toFinset, ((Wq i e.val : ℚ) : ℝ) = (((ps.map fun e => Wq i e.val).sum : ℚ) : ℝ) := by
    intro i ps hnd
    rw [List.sum_toFinset _ hnd, Rat.cast_list_sum, List.map_map]; rfl
  -- payoff at the profile
  have hexp : ∀ i, AGT.expectedPayoff (networkPayoff G) σ i =
      -((((a i).map fun en => en.2 * (en.1.map (Wq i)).sum).sum : ℚ) : ℝ) := by
    intro i
    rw [network_expected_payoff G σ hσ i]
    congr 1
    simp only [hcost]
    have := CK_exchange' G i (a i) (hvalid i) (fun S => ∑ e ∈ S, ((Wq i e.val : ℚ) : ℝ))
    simp only [hσdef, CK_sparse_val]
    rw [this]
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro en hen
    obtain ⟨ps, hps, hpath⟩ := hvalid i en hen
    simp only [Function.comp, Rat.cast_mul]
    rw [← hps, CK_listEdgeSet_eq, hlist i ps (CK_isPath_nodup G i ps hpath), List.map_map]
    rfl
  -- payoff after a pure deviation
  have hdev : ∀ (i : Fin G.players) (P : PathAction G i),
      AGT.expectedPayoff (networkPayoff G) (Function.update σ i (fun S => if S = P then 1 else 0)) i =
        -∑ e ∈ P.val, ((Wq i e.val : ℚ) : ℝ) := by
    intro i P
    have hσ' : AGT.IsMixedProfile (Function.update σ i (fun S => if S = P then 1 else 0)) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        refine ⟨fun S => by dsimp only; split_ifs <;> norm_num, ?_⟩
        rw [Finset.sum_ite_eq']; simp
      · rw [Function.update_of_ne hj]; exact hσ j
    rw [network_expected_payoff G _ hσ' i, Function.update_self]
    congr 1
    have hoth : ∀ j ∈ Finset.univ.erase i, ∀ Q : PathAction G j,
        Function.update σ i (fun S => if S = P then 1 else 0) j Q = σ j Q := by
      intro j hj Q
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have : ∀ Q : PathAction G i, (∑ e ∈ Q.val, (G.alpha e : ℝ) * (1 + ∑ j ∈ Finset.univ.erase i,
        ∑ R : PathAction G j, if e ∈ R.val then
          Function.update σ i (fun S => if S = P then 1 else 0) j R else 0)) =
        ∑ e ∈ Q.val, ((Wq i e.val : ℚ) : ℝ) := by
      intro Q
      rw [← hcost i Q.val]
      apply Finset.sum_congr rfl; intro e _
      congr 2
      apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro R _
      rw [hoth j hj R]
    simp only [this]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp
  unfold NetworkNash
  have hPeq : ∀ (i : Fin G.players) (es : List (Fin G.edges)), IsPath G i es →
      ∑ e ∈ es.toFinset, ((Wq i e.val : ℚ) : ℝ) = (((es.map fun e => Wq i e.val).sum : ℚ) : ℝ) :=
    fun i es hes => hlist i es (CK_isPath_nodup G i es hes)
  constructor
  · rintro ⟨-, hN⟩ i es hes
    have h := hN i ⟨es.toFinset, es, hes, rfl⟩
    rw [hdev, hexp] at h
    simp only at h
    rw [hPeq i es hes] at h
    have h' : ((((a i).map fun en => en.2 * (en.1.map (Wq i)).sum).sum : ℚ) : ℝ) ≤
        (((es.map fun e => Wq i e.val).sum : ℚ) : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    refine ⟨hσ, fun i P => ?_⟩
    obtain ⟨S, es, hes, rfl⟩ := P
    rw [hdev, hexp]
    simp only
    rw [hPeq i es hes]
    have h' := h i es hes
    have h'' : ((((a i).map fun en => en.2 * (en.1.map (Wq i)).sum).sum : ℚ) : ℝ) ≤
        (((es.map fun e => Wq i e.val).sum : ℚ) : ℝ) := by exact_mod_cast h'
    linarith
