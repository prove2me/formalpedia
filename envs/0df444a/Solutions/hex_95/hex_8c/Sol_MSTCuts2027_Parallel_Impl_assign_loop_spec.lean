-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.assign_loop_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:18:39.263783+00:00
-- url     : https://prove2.me/submissions/2a5e882a-5c3c-4163-a3e1-79f1b4023396

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_c7.hex_67.Thm_MSTCuts2027_Parallel_Impl_assign_node_spec
import Theorems.hex_3a.hex_73.Thm_MSTCuts2027_Parallel_Impl_assign_choice_correct

open MSTCuts2027.Parallel Prog

namespace AssignLoopAux

private theorem word_mem_assignCells {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n)
    (h : Loc.word a ∈ assignCells n x B) : 1 ≤ a ∧ a < 1 + n * n := by
  obtain ⟨e, -, h⟩ := h
  rcases h with h | h | h | h <;> simp only [Loc.word.injEq, reduceCtorEq] at h
  · subst h; exact ⟨one_le_tableAddr _ _, tableAddr_lt hx e.2⟩
  · subst h; exact ⟨one_le_tableAddr _ _, tableAddr_lt e.2 hx⟩

private theorem tree_notin {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n) (ha : treeBase n ≤ a) :
    Loc.word a ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; have := table_lt_treeBase (n := n); omega

private theorem cut_notin {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n) (ha : cutBase n ≤ a) :
    Loc.word a ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; have := table_lt_treeBase (n := n)
  have := treeBase_le_cutBase (n := n); omega

private theorem zero_notin {n x : ℕ} {B : Finset (Fin n)} (hx : x < n) :
    Loc.word 0 ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; omega

private theorem table_notin {n : ℕ} {x u v : Fin n} {B : Finset (Fin n)} (hu : u ∈ B) (hv : v ∈ B)
    (hx : x ∉ B) : Loc.word (tableAddr n u v) ∉ assignCells n x B := by
  rintro ⟨e, he, h⟩
  rcases h with h | h | h | h <;> simp only [Loc.word.injEq, reduceCtorEq] at h
  · have := tableAddr_inj v.2 e.2 h
    exact hx (by rw [show x = u from Fin.ext this.1.symm]; exact hu)
  · have := tableAddr_inj v.2 x.2 h
    exact hx (by rw [show x = v from Fin.ext this.2.symm]; exact hv)

private theorem lam_notin {n : ℕ} {x u v : Fin n} {B : Finset (Fin n)} (hu : u ∈ B) (hv : v ∈ B)
    (hx : x ∉ B) : Loc.real (lamAddr n u v) ∉ assignCells n x B := by
  rintro ⟨e, he, h⟩
  rcases h with h | h | h | h <;> simp only [Loc.real.injEq, reduceCtorEq] at h
  · have := lamAddr_inj v.2 e.2 h
    exact hx (by rw [show x = u from Fin.ext this.1.symm]; exact hu)
  · have := lamAddr_inj v.2 x.2 h
    exact hx (by rw [show x = v from Fin.ext this.2.symm]; exact hv)

private theorem ge_transfer {n : ℕ} {F : Finset (Fin n) → ℝ} {σ σ' : Store ℝ} {T : Finset (Fin n)}
    {u v : Fin n} (h : GoodEntry F σ T u v)
    (h1 : σ'.mem (tableAddr n u v) = σ.mem (tableAddr n u v))
    (h2 : σ'.mem (tableAddr n v u) = σ.mem (tableAddr n v u))
    (h3 : σ'.rmem (lamAddr n u v) = σ.rmem (lamAddr n u v))
    (h4 : σ'.rmem (lamAddr n v u) = σ.rmem (lamAddr n v u))
    (hc : ∀ a, cutBase n ≤ a → σ'.mem a = σ.mem a) : GoodEntry F σ' T u v := by
  obtain ⟨y, hy, z, hz, e1, e2, e3, e4, e5⟩ := h
  refine ⟨y, hy, z, hz, by rw [h1, e1], by rw [h2, e2], ?_, by rw [h3, e4], by rw [h4, e5]⟩
  rw [cutAt_congr (fun w _ => hc _ (cutAddr_ge y z w))]; exact e3

private theorem wr_disj {n x l j i' e w' e' : ℕ} (hx : x < n) (he : e < n) (hw' : w' < n) (he' : e' < n)
    (h2 : e ≠ w') (hxe : x ≠ e) (hxw' : x ≠ w') (hxe' : x ≠ e') :
    Disjoint (assignNodeWrites n x e) (assignNodeReads n x l j i' w' e') := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2'
  simp only [assignNodeWrites, assignNodeReads, Finset.mem_insert, Finset.mem_singleton] at h1 h2'
  have b1 := tableAddr_lt hx he; have b2 := tableAddr_lt he hx
  have t0 := table_lt_treeBase (n := n)
  have q1 := treeAddr_ge (n := n) x l j (2*i'); have q2 := treeAddr_ge (n := n) x l j (2*i'+1)
  have q3 := treeAddr_ge (n := n) x l (j+1) i'
  have o1 := one_le_tableAddr (n:=n) x e; have o2 := one_le_tableAddr (n:=n) e x
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2' with h | h | h | h | h | h | h | h <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h <;>
    first | omega | (have := tableAddr_inj (by omega) (by omega) h; omega) |
      (have := lamAddr_inj (by omega) (by omega) h; omega)

private theorem ww_disj {n x e e' : ℕ} (hx : x < n) (he : e < n) (he' : e' < n)
    (h1 : e ≠ e') (hxe : x ≠ e) (hxe' : x ≠ e') :
    Disjoint (assignNodeWrites n x e) (assignNodeWrites n x e') := by
  rw [Finset.disjoint_left]
  intro ℓ h1' h2'
  simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
  rcases h1' with rfl | rfl | rfl | rfl <;> rcases h2' with h | h | h | h <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h <;>
    first | omega | (have := tableAddr_inj (by omega) (by omega) h; omega) |
      (have := lamAddr_inj (by omega) (by omega) h; omega)

private theorem cells_notin {n x y e : ℕ} (hx : x < n) (hy : y < n) (he : e < n) (hye : y ≠ e)
    (hxy : x ≠ y) (hxe : x ≠ e) :
    Loc.word (tableAddr n x y) ∉ assignNodeWrites n x e ∧
    Loc.word (tableAddr n y x) ∉ assignNodeWrites n x e ∧
    Loc.real (lamAddr n x y) ∉ assignNodeWrites n x e ∧
    Loc.real (lamAddr n y x) ∉ assignNodeWrites n x e := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq,
      Loc.real.injEq, reduceCtorEq, or_false, false_or] at h <;>
    rcases h with h | h <;>
    first | (have := tableAddr_inj (by omega) (by omega) h; omega) |
      (have := lamAddr_inj (by omega) (by omega) h; omega)

private theorem cut_notin_node {n x e a : ℕ} (hx : x < n) (he : e < n) (ha : cutBase n ≤ a) :
    Loc.word a ∉ assignNodeWrites n x e := by
  intro h
  simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq,
      reduceCtorEq, or_false] at h
  have b1 := tableAddr_lt hx he; have b2 := tableAddr_lt he hx
  have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
  omega

private theorem tree_notin_node {n x e a : ℕ} (hx : x < n) (he : e < n) (ha : treeBase n ≤ a) :
    Loc.word a ∉ assignNodeWrites n x e := by
  intro h
  simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq,
      reduceCtorEq, or_false] at h
  have b1 := tableAddr_lt hx he; have b2 := tableAddr_lt he hx
  have := table_lt_treeBase (n := n)
  omega

end AssignLoopAux

namespace AssignLoopAux
open MSTCuts2027.Parallel.Impl

private theorem lt_wm {n : ℕ} (P : Oracle ℝ n) {k : ℕ} (h : k ≤ n + 2) : k ≤ (machine P).wordMax := by
  show k ≤ wordBound n
  unfold wordBound
  calc k ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _

/-- One node of round `j`, run in a memory `σ1` that agrees with `σ` outside the cells of pairs
`(x, e)`, `(e, x)`. -/
private theorem node_finish {n : ℕ} {F : Finset (Fin n) → ℝ} (P : Oracle ℝ n) {σ σ1 : Store ℝ} {x : Fin n}
    {l : ℕ} {L : List (Fin n)} (hF : IsSymmetricCutFunction F) (hx : x ∉ L)
    (hag : ∀ a, Loc.word a ∉ assignCells n x L.toFinset → σ1.mem a = σ.mem a)
    (hagr : ∀ a, Loc.real a ∉ assignCells n x L.toFinset → σ1.rmem a = σ.rmem a)
    (hσ1 : IsReady n σ1) {j i : ℕ} (hl : l < n) (hj : j + 1 < n) (hi : 2 * i + 1 < n)
    (w e : Fin n) (hwL : w ∈ L) (heL : e ∈ L) (hwe : w ≠ e)
    (hwj : σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ))
    (hch : (σ.mem (treeAddr n x l j (2 * i)) = ((w : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j (2 * i + 1)) = ((e : ℕ) : ℤ)) ∨
      (σ.mem (treeAddr n x l j (2 * i)) = ((e : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j (2 * i + 1)) = ((w : ℕ) : ℤ)))
    (hge : GoodEntry F σ L.toFinset w e)
    (hside : ∀ q : ℕ, σ.mem (tableAddr n w e) = (q : ℤ) →
      ((x ∈ cutAt n σ.mem q) ↔ (w ∈ cutAt n σ.mem q)))
    (hxw : GoodEntry F σ1 (insert x L.toFinset) x w) (vars : ℕ → ℤ)
    (hv0 : vars 0 = ((x : ℕ) : ℤ)) (hv1 : vars 1 = (l : ℤ)) (hv2 : vars 2 = (j : ℤ))
    (hv4 : vars 4 = (i : ℤ)) :
    ∃ o, Runs (machine P) algorithms
        (.call pAssignNode [.var 0, .var 1, .var 2, .var 4]) σ1 vars o ∧
      o.writes = assignNodeWrites n x e ∧ o.reads ⊆ assignNodeReads n x l j i w e ∧
      o.work ≤ 21 ∧ o.depth ≤ 21 ∧ GoodEntry F o.store (insert x L.toFinset) x e ∧
      ∀ a, cutBase n ≤ a → o.store.mem a = σ1.mem a := by
  have hxn := x.2; have hwn := w.2; have hen := e.2
  have hxw' : (x : ℕ) ≠ w := fun h => hx (by rw [show x = w from Fin.ext h]; exact hwL)
  have hxe' : (x : ℕ) ≠ e := fun h => hx (by rw [show x = e from Fin.ext h]; exact heL)
  have hwe' : (w : ℕ) ≠ e := fun h => hwe (Fin.ext h)
  have hwLf : w ∈ L.toFinset := List.mem_toFinset.2 hwL
  have heLf : e ∈ L.toFinset := List.mem_toFinset.2 heL
  have hxf : x ∉ L.toFinset := fun h => hx (List.mem_toFinset.1 h)
  have hW : wordBound n = (machine P).wordMax := rfl
  have htr : ∀ j' i', σ1.mem (treeAddr n x l j' i') = σ.mem (treeAddr n x l j' i') :=
    fun j' i' => hag _ (tree_notin hxn (treeAddr_ge _ _ _ _))
  have hcut : ∀ a, cutBase n ≤ a → σ1.mem a = σ.mem a := fun a ha => hag _ (cut_notin hxn ha)
  obtain ⟨y, hy, z, hz, t1, t2, hmc, l1, l2⟩ := hge
  have t1' : σ1.mem (tableAddr n w e) = (cutAddr n y z : ℤ) := by
    rw [hag _ (table_notin hwLf heLf hxf), t1]
  have l1' : σ1.rmem (lamAddr n w e) = lam F w e := by rw [hagr _ (lam_notin hwLf heLf hxf), l1]
  obtain ⟨y', hy', z', hz', d1, d2, d3, d4, d5⟩ := hxw
  have hside' := hside _ t1
  have hcC : cutAt n σ.mem (cutAddr n y z) = cutAt n σ1.mem (cutAddr n y z) :=
    (cutAt_congr (fun w' _ => hcut _ (cutAddr_ge y z w'))).symm
  obtain ⟨hcorr1, hcorr2⟩ := assign_choice_correct F x w e (cutAt n σ1.mem (cutAddr n y z))
    (cutAt n σ1.mem (cutAddr n y' z')) hF (fun h => hxw' (congrArg Fin.val h))
    (fun h => hxe' (congrArg Fin.val h)) hwe (by rw [← hcC]; exact hmc)
    (by rw [← hcC]; exact hside') d3
  obtain ⟨o, ho, hst1, hst2, hrd, hwr, hwk, hdp⟩ := assign_node_spec n P σ1 x l j i w e hσ1 hxn hl hj
    hi hwn hen hxw' hxe' hwe' (by rw [htr]; exact hwj) (by rw [htr, htr]; exact hch)
  have hne : tableAddr n x e ≠ tableAddr n e x := fun h => hxe' (tableAddr_inj hen hxn h).1
  have hner : lamAddr n x e ≠ lamAddr n e x := fun h => hxe' (lamAddr_inj hen hxn h).1
  have hcut1 : ∀ a, cutBase n ≤ a → o.store.mem a = σ1.mem a := by
    intro a ha
    have hb1 := tableAddr_lt hxn hen; have hb2 := tableAddr_lt hen hxn
    have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
    have ha1 : a ≠ tableAddr n x e := by omega
    have ha2 : a ≠ tableAddr n e x := by omega
    by_cases hc : σ1.rmem (lamAddr n w e) ≤ σ1.rmem (lamAddr n x w)
    · rw [hst1 hc]; simp [Function.update_of_ne ha1, Function.update_of_ne ha2]
    · rw [hst2 hc]; simp [Function.update_of_ne ha1, Function.update_of_ne ha2]
  have hgood : GoodEntry F o.store (insert x L.toFinset) x e := by
    by_cases hc : σ1.rmem (lamAddr n w e) ≤ σ1.rmem (lamAddr n x w)
    · have hc' : lam F w e ≤ lam F x w := by rw [← l1', ← d4]; exact hc
      obtain ⟨m1, m2⟩ := hcorr1 hc'
      have hs := hst1 hc
      refine ⟨y, Finset.mem_insert_of_mem hy, z, Finset.mem_insert_of_mem hz, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs]; simp [Function.update_of_ne hne, t1']
      · rw [hs]; simp [t1']
      · rw [cutAt_congr (fun w' _ => hcut1 _ (cutAddr_ge y z w'))]; exact m1
      · rw [hs]; simp [Function.update_of_ne hner, l1', m2]
      · rw [hs]; simp [l1', m2]
    · have hc' : ¬ lam F w e ≤ lam F x w := by rw [← l1', ← d4]; exact hc
      obtain ⟨m1, m2⟩ := hcorr2 hc'
      have hs := hst2 hc
      refine ⟨y', hy', z', hz', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs]; simp [Function.update_of_ne hne, d1]
      · rw [hs]; simp [d1]
      · rw [cutAt_congr (fun w' _ => hcut1 _ (cutAddr_ge y' z' w'))]; exact m1
      · rw [hs]; simp [Function.update_of_ne hner, d4, m2]
      · rw [hs]; simp [d4, m2]
  have hev : EvalListTo (machine P) σ1 vars [.var 0, .var 1, .var 2, .var 4]
      [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] ∅ := by
    refine evalListTo_cons (evalTo_natVar hv0 ?_) (evalListTo_cons (evalTo_natVar hv1 ?_)
      (evalListTo_cons (evalTo_natVar hv2 ?_) (evalListTo_cons (evalTo_natVar hv4 ?_)
        evalListTo_nil)))
    all_goals exact lt_wm P (by omega)
  obtain ⟨o', ho', hq⟩ := spec_call_halts (Q := fun o' => o'.writes = assignNodeWrites n x e ∧
      o'.reads ⊆ assignNodeReads n x l j i w e ∧ o'.work ≤ 21 ∧ o'.depth ≤ 21 ∧
      GoodEntry F o'.store (insert x L.toFinset) x e ∧
      ∀ a, cutBase n ≤ a → o'.store.mem a = σ1.mem a) hev ⟨o, ho, rfl⟩ (by
    rintro o'' rfl r hr
    have hr0 : r = ∅ := Finset.subset_empty.1 hr
    subst hr0
    refine ⟨hwr, by simpa using hrd, by dsimp only; omega, by dsimp only; omega, hgood, hcut1⟩)
  exact ⟨o', ho', hq⟩


private theorem node_data {n : ℕ} {F : Finset (Fin n) → ℝ} {σ : Store ℝ} {x : Fin n} {l : ℕ}
    {L : List (Fin n)} (hL : L.Nodup) (htree : IsRecursionTree σ.mem x l L)
    (hgood : Good F σ L.toFinset) {j i : ℕ} (hj : j < Nat.clog 2 L.length)
    (hi : 2 * i + 1 < roundSize L.length j) :
    ∃ (w e : Fin n) (ke kw : ℕ), ((ke = 2 * i ∧ kw = 2 * i + 1) ∨ (ke = 2 * i + 1 ∧ kw = 2 * i)) ∧
      w ∈ L ∧ e ∈ L ∧ w ≠ e ∧ σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
      σ.mem (treeAddr n x l j ke) = ((e : ℕ) : ℤ) ∧ σ.mem (treeAddr n x l j kw) = ((w : ℕ) : ℤ) ∧
      GoodEntry F σ L.toFinset w e ∧
      (∀ q : ℕ, σ.mem (tableAddr n w e) = (q : ℤ) →
        ((x ∈ cutAt n σ.mem q) ↔ (w ∈ cutAt n σ.mem q))) := by
  have hJ := le_refl (Nat.clog 2 L.length)
  obtain ⟨u, v, p, hu, hv, hp, hw⟩ := (htree.2 j hj).1 i hi
  have hne := tree_entries_ne htree hJ hL (le_of_lt hj) (by omega : 2 * i < _) hi
    (by omega : 2 * i ≠ 2 * i + 1)
  rw [hu, hv] at hne
  have huv : u ≠ v := fun h => hne (by rw [h])
  obtain ⟨u', hu'L, hu'⟩ := tree_entry_mem htree hJ (le_of_lt hj)
    (by omega : 2 * i < roundSize L.length j)
  obtain ⟨v', hv'L, hv'⟩ := tree_entry_mem htree hJ (le_of_lt hj) hi
  have huL : u ∈ L := by
    have : u = u' := Fin.ext (by rw [hu] at hu'; exact_mod_cast hu')
    rw [this]; exact hu'L
  have hvL : v ∈ L := by
    have : v = v' := Fin.ext (by rw [hv] at hv'; exact_mod_cast hv')
    rw [this]; exact hv'L
  have hg := hgood u (List.mem_toFinset.2 huL) v (List.mem_toFinset.2 hvL) huv
  obtain ⟨y, hy, z, hz, t1, t2, hmc, l1, l2⟩ := id hg
  have hpz : p = cutAddr n y z := by rw [hp] at t1; exact_mod_cast t1
  subst hpz
  unfold survivor at hw
  by_cases hs : (σ.mem (cutAddr n y z + x) ≠ 0 ↔ σ.mem (cutAddr n y z + u) ≠ 0)
  · rw [if_pos hs] at hw
    refine ⟨u, v, 2 * i + 1, 2 * i, Or.inr ⟨rfl, rfl⟩, huL, hvL, huv, hw, hv, hu, hg, ?_⟩
    intro q hq
    have : q = cutAddr n y z := by rw [t1] at hq; exact_mod_cast hq.symm
    subst this
    rw [mem_cutAt, mem_cutAt]; exact hs
  · rw [if_neg hs] at hw
    refine ⟨v, u, 2 * i, 2 * i + 1, Or.inl ⟨rfl, rfl⟩, hvL, huL, huv.symm, hw, hu, hv, hg.symm, ?_⟩
    intro q hq
    have : q = cutAddr n y z := by rw [t2] at hq; exact_mod_cast hq.symm
    subst this
    have hsep := hmc.1
    simp only [Separates, mem_cutAt] at hsep
    rw [mem_cutAt, mem_cutAt]
    tauto

private theorem sum_work_le (G : ℕ → Outcome ℝ) (B : ℕ) : ∀ m, (∀ i < m, (G i).work ≤ B) →
    (((List.range m).map G).map Outcome.work).sum ≤ m * B := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Nat.succ_mul]; omega


private theorem loop_main {n : ℕ} (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n)
    (l : ℕ) (L : List (Fin n)) (hF : IsSymmetricCutFunction F) (hσ : IsReady n σ) (hLne : L ≠ [])
    (hL : L.Nodup) (hln : l + L.length ≤ n) (hx : x ∉ L)
    (htree : IsRecursionTree σ.mem x l L) (hgood : Good F σ L.toFinset)
    (hroot : ∀ a : Fin n, σ.mem (treeAddr n x l (Nat.clog 2 L.length) 0) = ((a : ℕ) : ℤ) →
      GoodEntry F σ (insert x L.toFinset) x a) :
    ∀ k j, Nat.clog 2 L.length - j = k → j ≤ Nat.clog 2 L.length →
    ∃ o, Halts (machine P) algorithms Prog.pAssignLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      (∀ i < roundSize L.length j, ∀ y : Fin n,
        o.store.mem (treeAddr n x l j i) = ((y : ℕ) : ℤ) →
        GoodEntry F o.store (insert x L.toFinset) x y) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ assignCells n x L.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n {x} L.toFinset ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
        ℓ ∈ lamCells n {x} L.toFinset ∨ ℓ ∈ lamCells n L.toFinset L.toFinset) ∧
      o.work ≤ 24 * roundSize L.length j ∧ o.depth ≤ 24 * (Nat.clog 2 L.length - j + 1) := by
  have hs1 : 1 ≤ L.length := by
    rcases L with _ | ⟨a, L⟩
    · exact absurd rfl hLne
    · simp
  have hxn := x.2
  have hl : l < n := by omega
  have hsn : L.length ≤ n := by omega
  have hclog : Nat.clog 2 L.length < n := clog_lt_of_le hsn (by omega)
  have hxL : ∀ y ∈ L, (x : ℕ) ≠ y := fun y hy h => hx (by rw [show x = y from Fin.ext h]; exact hy)
  intro k
  induction k with
  | zero =>
    intro j hk hj
    have hjc : j = Nat.clog 2 L.length := by omega
    subst hjc
    have hc : roundSize L.length (Nat.clog 2 L.length) = 1 := roundSize_clog hs1
    apply spec_of_halts (body := assignLoopBody) rfl
    have hcond := evalTo_le (S := ∅) (evalTo_natVar (M := machine P) (σ := σ)
      (vars := frame [((x : ℕ) : ℤ), (l : ℤ), (Nat.clog 2 L.length : ℤ),
        (roundSize L.length (Nat.clog 2 L.length) : ℤ)]) (i := 3) rfl (lt_wm P (by omega)))
      (evalTo_natConst 1 (lt_wm P (by omega)))
    refine spec_ite hcond ?_
    rw [if_pos (by rw [hc]; simp)]
    refine spec_skip ?_
    intro r hr
    rw [Finset.subset_empty.1 hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi y hy
      have : i = 0 := by omega
      subst this; exact hroot y hy
    · intro ℓ hℓ; simp at hℓ
    · intro ℓ hℓ; simp at hℓ
    · dsimp only; omega
    · dsimp only; omega
  | succ k ih =>
    intro j hk hj
    have hjc : j < Nat.clog 2 L.length := by omega
    have hc1' : 1 < roundSize L.length j := one_lt_roundSize hs1 hjc
    have hcs' : roundSize L.length j ≤ L.length := roundSize_le_self _ j
    have hcarry0 := (htree.2 j hjc).2
    generalize hc_def : roundSize L.length j = c at hc1' hcs' hcarry0 ⊢
    have hc' : roundSize L.length (j + 1) = (c + 1) / 2 := by rw [← hc_def]; rfl
    obtain ⟨o1, hH1, hP1, hW1, hR1, hwk1, hdp1⟩ := ih (j + 1) (by omega) (by omega)
    have hag : ∀ a, Loc.word a ∉ assignCells n x L.toFinset → o1.store.mem a = σ.mem a :=
      fun a ha => hH1.frame_mem (fun h => ha (hW1 _ h))
    have hagr : ∀ a, Loc.real a ∉ assignCells n x L.toFinset → o1.store.rmem a = σ.rmem a :=
      fun a ha => hH1.frame_rmem (fun h => ha (hW1 _ h))
    have hσ1 : IsReady n o1.store := isReady_of_halts hσ hH1 (fun h => zero_notin hxn (hW1 _ h))
    have hent : ∀ p q, p < c → q < c → p ≠ q →
        σ.mem (treeAddr n x l j p) ≠ σ.mem (treeAddr n x l j q) :=
      fun p q hp hq hpq => tree_entries_ne htree le_rfl hL (le_of_lt hjc) (by omega) (by omega) hpq
    have hnd : ∀ i, ∃ (w e : Fin n) (ke kw : ℕ) (o : Outcome ℝ), 2 * i + 1 < c →
        (((ke = 2 * i ∧ kw = 2 * i + 1) ∨ (ke = 2 * i + 1 ∧ kw = 2 * i)) ∧ w ∈ L ∧ e ∈ L ∧
        w ≠ e ∧ σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j ke) = ((e : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j kw) = ((w : ℕ) : ℤ) ∧
        Runs (machine P) algorithms (.call pAssignNode [.var 0, .var 1, .var 2, .var 4]) o1.store
          (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4
            (((0 : ℕ) : ℤ) + (i : ℤ))) o ∧
        o.writes = assignNodeWrites n x e ∧ o.reads ⊆ assignNodeReads n x l j i w e ∧
        o.work ≤ 21 ∧ o.depth ≤ 21 ∧ GoodEntry F o.store (insert x L.toFinset) x e ∧
        ∀ a, cutBase n ≤ a → o.store.mem a = o1.store.mem a) := by
      intro i
      by_cases hi : 2 * i + 1 < c
      · obtain ⟨w, e, ke, kw, hk, hwL, heL, hwe, hwj, hke, hkw, hge, hside⟩ :=
          node_data hL htree hgood hjc (by rw [hc_def]; exact hi)
        have hxw : GoodEntry F o1.store (insert x L.toFinset) x w :=
          hP1 i (by omega) w (by rw [hag _ (tree_notin hxn (treeAddr_ge _ _ _ _))]; exact hwj)
        obtain ⟨o, ho, hrest⟩ := node_finish P hF hx hag hagr hσ1 hl (by omega) (by omega) w e
          hwL heL hwe hwj (by
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨hke, hkw⟩
            · exact Or.inl ⟨hkw, hke⟩) hge hside hxw
          (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4
            (((0 : ℕ) : ℤ) + (i : ℤ))) (by simp [frame]) (by simp [frame])
          (by simp [frame]) (by simp)
        exact ⟨w, e, ke, kw, o, fun _ => ⟨hk, hwL, heL, hwe, hwj, hke, hkw, ho, hrest⟩⟩
      · exact ⟨x, x, 0, 0, ⟨σ, fun _ => 0, ∅, ∅, 0, 0⟩, fun h => absurd h hi⟩
    choose W E KE KW G hG using hnd
    have hcomp : ((List.range (c / 2)).map G).Pairwise Compatible := by
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      obtain ⟨hka, hwLa, heLa, -, -, hkea, hkwa, -, hwra, hrda, -⟩ := hG a (by omega)
      obtain ⟨hkb, hwLb, heLb, -, -, hkeb, hkwb, -, hwrb, hrdb, -⟩ := hG b (by omega)
      have d1 : ((E a : Fin n) : ℕ) ≠ E b := fun h => hent (KE a) (KE b) (by omega) (by omega)
        (by omega) (by rw [hkea, hkeb, h])
      have d2 : ((E a : Fin n) : ℕ) ≠ W b := fun h => hent (KE a) (KW b) (by omega) (by omega)
        (by omega) (by rw [hkea, hkwb, h])
      have d3 : ((E b : Fin n) : ℕ) ≠ W a := fun h => hent (KE b) (KW a) (by omega) (by omega)
        (by omega) (by rw [hkeb, hkwa, h])
      refine ⟨?_, ?_, ?_⟩
      · rw [hwra, hwrb]
        exact ww_disj hxn (E a).2 (E b).2 d1 (hxL _ heLa) (hxL _ heLb)
      · rw [hwra]
        exact Disjoint.mono_right hrdb (wr_disj hxn (E a).2 (W b).2 (E b).2 d2 (hxL _ heLa)
          (hxL _ hwLb) (hxL _ heLb))
      · rw [hwrb]
        exact Disjoint.mono_left hrda (wr_disj hxn (E b).2 (W a).2 (E a).2 d3 (hxL _ heLb)
          (hxL _ hwLa) (hxL _ heLa)).symm
    have hdisj := compatible_pairwise_disjoint hcomp
    have hmemouts : ∀ o ∈ (List.range (c / 2)).map G, ∃ i < c / 2, o = G i := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      exact ⟨i, List.mem_range.1 hi, rfl⟩
    have hv3 : frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)] 3 = (c : ℤ) := rfl
    apply spec_of_halts (body := assignLoopBody) rfl
    have hcond := evalTo_le (S := ∅) (evalTo_natVar (M := machine P) (σ := σ) hv3
      (lt_wm P (by omega))) (evalTo_natConst 1 (lt_wm P (by omega)))
    refine spec_ite hcond ?_
    have h0 : (if (c : ℤ) ≤ ((1 : ℕ) : ℤ) then (1 : ℤ) else 0) = 0 := if_neg (by push_cast; omega)
    rw [h0, if_neg (by simp)]
    have hargs : EvalListTo (machine P) σ (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        [.var 0, .var 1, .var 2 + 1, (.var 3 + 1) / 2]
        [((x : ℕ) : ℤ), (l : ℤ), ((j + 1 : ℕ) : ℤ), ((roundSize L.length (j + 1) : ℕ) : ℤ)] ∅ := by
      rw [hc']
      exact evalListTo_cons (evalTo_natVar rfl (lt_wm P (by omega)))
        (evalListTo_cons (evalTo_natVar rfl (lt_wm P (by omega)))
          (evalListTo_cons (evalTo_natAdd (evalTo_natVar rfl (lt_wm P (by omega)))
            (evalTo_natConst 1 (lt_wm P (by omega))) (lt_wm P (by omega)))
            (evalListTo_cons (evalTo_natDiv (evalTo_natAdd (evalTo_natVar rfl (lt_wm P (by omega)))
              (evalTo_natConst 1 (lt_wm P (by omega))) (lt_wm P (by omega)))
              (evalTo_natConst 2 (lt_wm P (by omega))) (lt_wm P (by omega))) evalListTo_nil)))
    refine spec_seq (spec_call_halts hargs ⟨o1, hH1, rfl⟩ ?_)
    rintro _ rfl r1 hr1
    obtain rfl := Finset.subset_empty.1 hr1
    dsimp only
    have hlo : EvalTo (machine P) o1.store (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        0 ((0 : ℕ) : ℤ) ∅ := evalTo_natConst 0 (lt_wm P (by omega))
    have hhi : EvalTo (machine P) o1.store (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        (.var 3 / 2) ((c / 2 : ℕ) : ℤ) ∅ :=
      evalTo_natDiv (evalTo_natVar hv3 (lt_wm P (by omega))) (evalTo_natConst 2 (lt_wm P (by omega)))
        (lt_wm P (by omega))
    have hm : (((c / 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).toNat = c / 2 := by
      simp only [Nat.cast_zero, sub_zero, Int.toNat_natCast]
    refine spec_parFor hlo hhi G ?_ (by rw [hm]; exact hcomp) ?_
    · rw [hm]
      intro i hi
      exact (hG i (by omega)).2.2.2.2.2.2.2.1
    rw [hm]
    intro r2 hr2 r0 hr0
    obtain rfl := Finset.subset_empty.1 hr2
    obtain rfl := Finset.subset_empty.1 hr0
    simp only [parOutcome]
    have hσ2w : ∀ a, (∀ i < c / 2, Loc.word a ∉ assignNodeWrites n x (E i)) →
        (parStore o1.store ((List.range (c / 2)).map G)).mem a = o1.store.mem a := by
      intro a h
      refine parStore_mem_not a _ _ (fun o ho => ?_)
      obtain ⟨i, hi, rfl⟩ := hmemouts o ho
      rw [(hG i (by omega)).2.2.2.2.2.2.2.2.1]; exact h i hi
    have hσ2r : ∀ a, (∀ i < c / 2, Loc.real a ∉ assignNodeWrites n x (E i)) →
        (parStore o1.store ((List.range (c / 2)).map G)).rmem a = o1.store.rmem a := by
      intro a h
      refine parStore_rmem_not a _ _ (fun o ho => ?_)
      obtain ⟨i, hi, rfl⟩ := hmemouts o ho
      rw [(hG i (by omega)).2.2.2.2.2.2.2.2.1]; exact h i hi
    have hEn : ∀ i, ((E i : Fin n) : ℕ) < n := fun i => (E i).2
    have hσ2cut : ∀ a, cutBase n ≤ a →
        (parStore o1.store ((List.range (c / 2)).map G)).mem a = o1.store.mem a :=
      fun a ha => hσ2w a (fun i _ => cut_notin_node hxn (hEn i) ha)
    have hσ2tree : ∀ j' i', (parStore o1.store ((List.range (c / 2)).map G)).mem
        (treeAddr n x l j' i') = σ.mem (treeAddr n x l j' i') := by
      intro j' i'
      rw [hσ2w _ (fun i _ => tree_notin_node hxn (hEn i) (treeAddr_ge _ _ _ _)),
        hag _ (tree_notin hxn (treeAddr_ge _ _ _ _))]
    have hunw : ∀ y : Fin n, y ∈ L → (∀ i < c / 2, (y : ℕ) ≠ E i) →
        GoodEntry F o1.store (insert x L.toFinset) x y →
        GoodEntry F (parStore o1.store ((List.range (c / 2)).map G)) (insert x L.toFinset) x y := by
      intro y hyL hyE hge
      have hnot : ∀ i < c / 2, _ := fun i hi => cells_notin hxn y.2 (hEn i) (hyE i hi) (hxL y hyL)
        (hxL (E i) (hG i (by omega)).2.2.1)
      exact ge_transfer hge (hσ2w _ fun i hi => (hnot i hi).1) (hσ2w _ fun i hi => (hnot i hi).2.1)
        (hσ2r _ fun i hi => (hnot i hi).2.2.1) (hσ2r _ fun i hi => (hnot i hi).2.2.2) hσ2cut
    have hwrit : ∀ i < c / 2,
        GoodEntry F (parStore o1.store ((List.range (c / 2)).map G)) (insert x L.toFinset) x (E i) := by
      intro i hi
      obtain ⟨-, -, -, -, -, -, -, -, hwr, -, -, -, hge, hcutG⟩ := hG i (by omega)
      have hin : G i ∈ (List.range (c / 2)).map G := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ge_transfer hge
        (parStore_mem_of _ _ _ hdisj _ hin (by rw [hwr]; simp [assignNodeWrites]))
        (parStore_mem_of _ _ _ hdisj _ hin (by rw [hwr]; simp [assignNodeWrites]))
        (parStore_rmem_of _ _ _ hdisj _ hin (by rw [hwr]; simp [assignNodeWrites]))
        (parStore_rmem_of _ _ _ hdisj _ hin (by rw [hwr]; simp [assignNodeWrites]))
        (fun a ha => by rw [hσ2cut a ha, hcutG a ha])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk y hy
      rw [hσ2tree] at hy
      by_cases hk2 : k / 2 < c / 2
      · obtain ⟨hki, hwL, heL, -, hwj, hke, hkw, -⟩ := hG (k / 2) (by omega)
        rcases (show k = KE (k / 2) ∨ k = KW (k / 2) by omega) with h | h
        · rw [h, hke] at hy
          have : y = E (k / 2) := Fin.ext (by exact_mod_cast hy.symm)
          rw [this]; exact hwrit _ hk2
        · rw [h, hkw] at hy
          have : y = W (k / 2) := Fin.ext (by exact_mod_cast hy.symm)
          rw [this]
          refine hunw _ hwL (fun i hi hWE => ?_) (hP1 (k / 2) (by omega) _ (by
            rw [hag _ (tree_notin hxn (treeAddr_ge _ _ _ _)), hwj]))
          obtain ⟨hki', -, -, -, -, hke', -⟩ := hG i (by omega)
          rcases eq_or_ne i (k / 2) with rfl | hne
          · exact hent (KW (k / 2)) (KE (k / 2)) (by omega) (by omega) (by omega)
              (by rw [hkw, hke', hWE])
          · exact hent (KW (k / 2)) (KE i) (by omega) (by omega) (by omega)
              (by rw [hkw, hke', hWE])
      · have hodd : c % 2 = 1 := by omega
        have hk' : k = c - 1 := by omega
        have hcarry := hcarry0 hodd hc1'
        obtain ⟨y', hy'L, hy'⟩ := tree_entry_mem htree le_rfl (le_of_lt hjc)
          (show c - 1 < roundSize L.length j by omega)
        rw [hk'] at hy
        have hyy : y = y' := Fin.ext (by rw [hy] at hy'; exact_mod_cast hy')
        subst hyy
        refine hunw y hy'L (fun i hi hyE => ?_) (hP1 (c / 2) (by omega) y (by
          rw [hag _ (tree_notin hxn (treeAddr_ge _ _ _ _)), hcarry, hy]))
        obtain ⟨hki', -, -, -, -, hke', -⟩ := hG i (by omega)
        exact hent (c - 1) (KE i) (by omega) (by omega) (by omega) (by rw [hy, hke', hyE])
    · intro ℓ hℓ
      rcases Finset.mem_union.1 hℓ with h | h
      · exact hW1 _ h
      · rcases (mem_foldl_union Outcome.writes ℓ _ _).1 h with h | ⟨o, ho, h⟩
        · simp at h
        · obtain ⟨i, hi, rfl⟩ := hmemouts o ho
          obtain ⟨-, -, heL, -, -, -, -, -, hwr, -⟩ := hG i (by omega)
          rw [hwr] at h
          simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton] at h
          exact ⟨E i, List.mem_toFinset.2 heL, h⟩
    · intro ℓ hℓ
      simp only [Finset.empty_union, Finset.mem_union] at hℓ
      rcases hℓ with h | h
      · exact hR1 _ h
      · rcases (mem_foldl_union Outcome.reads ℓ _ _).1 h with h | ⟨o, ho, h⟩
        · simp at h
        · obtain ⟨i, hi, rfl⟩ := hmemouts o ho
          obtain ⟨-, hwL, heL, -, -, -, -, -, -, hrd, -⟩ := hG i (by omega)
          have h' := hrd h
          simp only [assignNodeReads, Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; exact ⟨j, by omega, 2 * i, by omega, rfl⟩
          · right; left; exact ⟨j, by omega, 2 * i + 1, by omega, rfl⟩
          · right; left; exact ⟨j + 1, by omega, i, by omega, rfl⟩
          · right; right; left
            exact ⟨x, Finset.mem_singleton_self _, W i, List.mem_toFinset.2 hwL, rfl⟩
          · right; right; right; left
            exact ⟨W i, List.mem_toFinset.2 hwL, E i, List.mem_toFinset.2 heL, rfl⟩
          · right; right; right; right; left
            exact ⟨x, Finset.mem_singleton_self _, W i, List.mem_toFinset.2 hwL, rfl⟩
          · right; right; right; right; right
            exact ⟨W i, List.mem_toFinset.2 hwL, E i, List.mem_toFinset.2 heL, rfl⟩
    · have hsum := sum_work_le G 21 (c / 2) (fun i hi => (hG i (by omega)).2.2.2.2.2.2.2.2.2.2.1)
      rw [hc'] at hwk1
      have : (c + 1) / 2 + c / 2 = c := by omega
      have : 1 ≤ c / 2 := by omega
      nlinarith
    · have hmax : List.foldr max 0 (List.map Outcome.depth (List.map G (List.range (c / 2)))) ≤ 21 := by
        refine foldr_max_le (fun t ht => ?_)
        simp only [List.mem_map, List.mem_range] at ht
        obtain ⟨o, ⟨i, hi, rfl⟩, rfl⟩ := ht
        exact (hG i (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
      omega

end AssignLoopAux

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (j : ℕ),
    IsSymmetricCutFunction F →
    IsReady n σ → L ≠ [] → L.Nodup → l + L.length ≤ n → x ∉ L → j ≤ Nat.clog 2 L.length →
    IsRecursionTree σ.mem x l L → Good F σ L.toFinset →
    (∀ a : Fin n, σ.mem (treeAddr n x l (Nat.clog 2 L.length) 0) = ((a : ℕ) : ℤ) →
      GoodEntry F σ (insert x L.toFinset) x a) →
    ∃ o, Halts (machine P) algorithms Prog.pAssignLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      (∀ i < roundSize L.length j, ∀ y : Fin n,
        o.store.mem (treeAddr n x l j i) = ((y : ℕ) : ℤ) →
        GoodEntry F o.store (insert x L.toFinset) x y) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ assignCells n x L.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n {x} L.toFinset ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
        ℓ ∈ lamCells n {x} L.toFinset ∨ ℓ ∈ lamCells n L.toFinset L.toFinset) ∧
      o.work ≤ c * roundSize L.length j ∧ o.depth ≤ c * (Nat.clog 2 L.length - j + 1) := by
  refine ⟨24, ?_⟩
  intro n F P σ x l L j hF hσ hLne hL hln hx hj htree hgood hroot
  exact AssignLoopAux.loop_main F P σ x l L hF hσ hLne hL hln hx htree hgood hroot _ j rfl hj
