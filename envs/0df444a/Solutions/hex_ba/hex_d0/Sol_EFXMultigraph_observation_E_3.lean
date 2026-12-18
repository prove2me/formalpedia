-- Prove2me | solution 1 for EFXMultigraph.observation_E_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:15:36.757142+00:00
-- url     : https://prove2.me/submissions/de82abcb-bf21-4fca-bbdf-10e2049f667a

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKGEB

open EFXMultigraph

variable {n m : ℕ}

lemma mem_Eij (Γ : Multigraph n m) (i j : Fin n) (g : Fin m) :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) (i : Fin n) (g : Fin m) : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left _ _

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2
  rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨h, h'⟩
  · exact hjk h
  · exact hjk (h'.trans h)

lemma E_disj_Eij (Γ : Multigraph n m) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    Disjoint (Γ.E i) (Γ.Eij j k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_E] at h1; rw [mem_Eij] at h2; rw [h2] at h1
  rcases Sym2.mem_iff.1 h1 with h | h
  · exact hij h
  · exact hik h

lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma v_empty_le (x : Fin n) (S : Finset (Fin m)) : I.v x ∅ ≤ I.v x S :=
  I.mono x _ _ (Finset.empty_subset _)

/-- If `a_{t,y} ⪯_t c` for all `y ≠ t` and `v_t(∅) ≤ c`, every unit bundle is worth at most `c`. -/
lemma unit_le (t : Fin n) (c : ℝ)
    (hfav : ∀ y, y ≠ t → I.v t (U.a t y) ≤ c) (h0 : I.v t ∅ ≤ c) (B : Finset (Fin m))
    (hB : U.IsUnit B) : I.v t B ≤ c := by
  obtain ⟨i, j, hij, hB⟩ := hB
  by_cases hi : i = t
  · subst hi
    rcases hB with rfl | rfl
    · exact hfav j (Ne.symm hij)
    · exact le_trans (U.a_ge_b i j) (hfav j (Ne.symm hij))
  by_cases hj : j = t
  · subst hj
    have h := le_a_ij U j i
    rcases hB with rfl | rfl
    · exact le_trans h.1 (hfav i hi)
    · exact le_trans h.2.1 (hfav i hi)
  · have hsub : B ⊆ I.graph.Eij i j := by
      rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    have he : B ∩ I.graph.E t = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hsub (E_disj_Eij I.graph (Ne.symm hi) (Ne.symm hj)).symm)
    rw [I.supported t B, he]; exact h0

/-- A unit bundle either avoids `E_t` or lies in some `E_{t,j}` and is worth at most `a_{t,j}`. -/
lemma unit_cases (t : Fin n) (B : Finset (Fin m)) (hB : U.IsUnit B) :
    B ∩ I.graph.E t = ∅ ∨
      ∃ j, j ≠ t ∧ B ⊆ I.graph.Eij t j ∧ I.v t B ≤ I.v t (U.a t j) := by
  obtain ⟨i, j, hij, hB⟩ := hB
  by_cases hi : i = t
  · subst hi
    right; refine ⟨j, Ne.symm hij, ?_, ?_⟩
    · rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    · rcases hB with rfl | rfl
      · exact le_refl _
      · exact U.a_ge_b i j
  by_cases hj : j = t
  · subst hj
    right; refine ⟨i, hi, ?_, ?_⟩
    · rw [Eij_comm]
      rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    · have h := le_a_ij U j i
      rcases hB with rfl | rfl
      · exact h.1
      · exact h.2.1
  · left
    have hsub : B ⊆ I.graph.Eij i j := by
      rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hsub (E_disj_Eij I.graph (Ne.symm hi) (Ne.symm hj)).symm)

variable {U}

lemma orient_mem {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (hl : g ∈ X l) : l = i ∨ l = j := by
  by_contra h
  push Not at h
  exact Finset.disjoint_left.1 (E_disj_Eij I.graph h.1 h.2) (hO.2 l hl) hg

lemma inter_empty_of_ne {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n}
    (hi : l ≠ i) (hj : l ≠ j) : X l ∩ I.graph.Eij i j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hl hg; rcases orient_mem hO hg hl with h | h <;> contradiction

lemma disj_alloc_iff {X : Alloc n m} {B : Finset (Fin m)} :
    Disjoint B (allocated X) ↔ ∀ l, Disjoint B (X l) := by
  simp [allocated, Finset.disjoint_biUnion_right]

lemma unalloc_of {X : Alloc n m} (hO : IsOrientation I.graph X) {i j : Fin n}
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij i j) (hi : Disjoint B (X i))
    (hj : Disjoint B (X j)) : Disjoint B (allocated X) := by
  rw [disj_alloc_iff]; intro l
  by_cases hli : l = i
  · subst hli; exact hi
  by_cases hlj : l = j
  · subst hlj; exact hj
  rw [Finset.disjoint_left]; intro g hgB hgl
  rcases orient_mem hO (hB hgB) hgl with h | h <;> contradiction

lemma isUnit_a {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.a i j) := ⟨i, j, h, Or.inl rfl⟩
lemma isUnit_b {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.b i j) := ⟨i, j, h, Or.inr rfl⟩

/-- An agent holding at most one unit bundle has one of the three admissible holdings in every
`E_{x,j}`. -/
lemma holds_of_amo {X : Alloc n m} {x : Fin n} (h : HoldsAtMostOneUnit U X x) (j : Fin n)
    (hj : j ≠ x) :
    Holds I.graph X x j (U.a x j) ∨ Holds I.graph X x j (U.b j x) ∨ Holds I.graph X x j ∅ := by
  unfold Holds
  rcases h with h0 | ⟨j0, hj0, h | h⟩
  · right; right; rw [h0, Finset.empty_inter]
  · rw [h]
    by_cases hjj : j = j0
    · subst hjj; left; exact Finset.inter_eq_left.2 (a_sub U x j)
    · right; right
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U x j0) (Eij_disj I.graph x (Ne.symm hjj)))
  · rw [h]
    by_cases hjj : j = j0
    · subst hjj; right; left; rw [Eij_comm]; exact Finset.inter_eq_left.2 (b_sub U j x)
    · right; right
      have hs : U.b j0 x ⊆ I.graph.Eij x j0 := by rw [Eij_comm]; exact b_sub U j0 x
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hs (Eij_disj I.graph x (Ne.symm hjj)))

lemma acyc_of_rank {R : Fin n → Fin n → Prop} (f : Fin n → ℕ) (hf : ∀ u w, R u w → f w < f u)
    (hin : ∀ w u u', R u w → R u' w → u = u') : (SimpleGraph.fromRel R).IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  set d := c.rotate x hx
  have hmin' : ∀ y ∈ d.support, f x ≤ f y := by
    intro y hy
    exact hmin y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hx).1 hy))
  have hnn := hc'.not_nil
  have hy := SimpleGraph.Walk.adj_snd hnn
  have hz := SimpleGraph.Walk.adj_penultimate hnn
  have hne := hc'.snd_ne_penultimate
  have hfy := hmin' _ (d.getVert_mem_support 1)
  have hfz := hmin' _ (d.getVert_mem_support (d.length - 1))
  rw [SimpleGraph.fromRel_adj] at hy hz
  have ry : R d.snd x := by
    rcases hy.2 with h | h
    · exact absurd (hf _ _ h) (not_lt.2 hfy)
    · exact h
  have rz : R d.penultimate x := by
    rcases hz.2 with h | h
    · exact h
    · exact absurd (hf _ _ h) (not_lt.2 hfz)
  exact hne (hin x _ _ ry rz)

end EFXMultigraph.PKGEB
namespace EFXMultigraph.PKGEB

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

/-- `Choose(i)` dominates every unit bundle that is unallocated after `i` dropped her bundle. -/
lemma choose_le {Y0 : Alloc n m} {i : Fin n} (hO : IsOrientation I.graph Y0) (h0 : Y0 i = ∅)
    (hhold : ∀ j, j ≠ i → Holds I.graph Y0 j i (U.a j i) ∨ Holds I.graph Y0 j i (U.b i j) ∨
      Holds I.graph Y0 j i ∅)
    {B : Finset (Fin m)} (hB : IsChoose U Y0 i B) (B' : Finset (Fin m)) (hB'u : U.IsUnit B')
    (hB'd : Disjoint B' (allocated Y0)) : I.v i B' ≤ I.v i B := by
  have hcand : ∀ C, FreeCandidate U Y0 i C → I.v i C ≤ I.v i B := fun C hC =>
    (hB.1 ⟨C, hC⟩).2 C hC
  rcases unit_cases U i B' hB'u with he | ⟨j, hji, hsub, hle⟩
  · rw [I.supported i B', he]; exact v_empty_le _ _
  have hd_j : Disjoint B' (Y0 j) := disj_alloc_iff.1 hB'd j
  have hEji : I.graph.Eij j i = I.graph.Eij i j := Eij_comm _ _ _
  rcases hhold j hji with h | h | h
  · -- `j` holds `a_{j,i}`: the free part is `b_{j,i}`
    have hC : FreeCandidate U Y0 i (U.b j i) := by
      refine ⟨⟨j, hji, Or.inr rfl⟩, unalloc_of hO (b_sub U j i) ?_ ?_⟩
      · rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ U.a j i := by
          rw [← h]; exact Finset.mem_inter.2 ⟨hgX, b_sub U j i hgb⟩
        exact Finset.disjoint_left.1 (U.disjoint j i) this hgb
      · rw [h0]; exact Finset.disjoint_empty_right _
    have hs : B' ⊆ U.b j i := by
      rw [← E_sdiff_a U j i]; intro g hg
      refine Finset.mem_sdiff.2 ⟨hEji ▸ hsub hg, fun hga => ?_⟩
      have : g ∈ Y0 j := by
        have : g ∈ Y0 j ∩ I.graph.Eij j i := by rw [h]; exact hga
        exact (Finset.mem_inter.1 this).1
      exact Finset.disjoint_left.1 hd_j hg this
    exact le_trans (I.mono _ _ _ hs) (hcand _ hC)
  · -- `j` holds `b_{i,j}`: the free part is `a_{i,j}`
    have hC : FreeCandidate U Y0 i (U.a i j) := by
      refine ⟨⟨j, hji, Or.inl rfl⟩, unalloc_of hO (a_sub U i j) ?_ ?_⟩
      · rw [h0]; exact Finset.disjoint_empty_right _
      · rw [Finset.disjoint_left]; intro g hga hgX
        have : g ∈ U.b i j := by
          rw [← h]; exact Finset.mem_inter.2 ⟨hgX, hEji ▸ a_sub U i j hga⟩
        exact Finset.disjoint_left.1 (U.disjoint i j) hga this
    have hs : B' ⊆ U.a i j := by
      rw [← E_sdiff_b U i j]; intro g hg
      refine Finset.mem_sdiff.2 ⟨hsub hg, fun hgb => ?_⟩
      have : g ∈ Y0 j := by
        have : g ∈ Y0 j ∩ I.graph.Eij j i := by rw [h]; exact hgb
        exact (Finset.mem_inter.1 this).1
      exact Finset.disjoint_left.1 hd_j hg this
    exact le_trans (I.mono _ _ _ hs) (hcand _ hC)
  · -- nothing of `E_{i,j}` is allocated: `a_{i,j}` is free
    have hC : FreeCandidate U Y0 i (U.a i j) := by
      refine ⟨⟨j, hji, Or.inl rfl⟩, unalloc_of hO (a_sub U i j) ?_ ?_⟩
      · rw [h0]; exact Finset.disjoint_empty_right _
      · rw [Finset.disjoint_left]; intro g hga hgX
        have : g ∈ Y0 j ∩ I.graph.Eij j i :=
          Finset.mem_inter.2 ⟨hgX, hEji ▸ a_sub U i j hga⟩
        rw [h] at this; simp at this
    exact le_trans hle (hcand _ hC)

lemma updD_p (X : Alloc n m) {p qk : Fin n} (h : qk ≠ p) :
    updateDAssign U X p qk p = U.a p qk := by
  unfold updateDAssign; rw [Function.update_of_ne (Ne.symm h), Function.update_self]

lemma updD_qk (X : Alloc n m) (p qk : Fin n) : updateDAssign U X p qk qk = ∅ := by
  unfold updateDAssign; rw [Function.update_self]

lemma updD_o (X : Alloc n m) {p qk x : Fin n} (hp : x ≠ p) (hq : x ≠ qk) :
    updateDAssign U X p qk x = X x := by
  unfold updateDAssign; rw [Function.update_of_ne hq, Function.update_of_ne hp]

/-- **Observation E.3.** -/
theorem obsE3 (I : MultigraphInstance n m) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r)
    (Xhat : Alloc n m) (hD : UpdateDResult U X p (q (Fin.last d)) Xhat) :
    IsSimpleHeightOne U Xhat ∧ (∀ t, t ≠ q (Fin.last d) → ∀ y, ¬ Resents U Xhat t y) ∧
    WeakMostResents U Xhat (q (Fin.last d)) p ∧ ∀ i, ¬ IsResented U Xhat (q i) := by
  obtain ⟨-, -, hqp, -, hqr, hall, hres, hmono, -⟩ := hset
  obtain ⟨B, hB, rfl⟩ := hD
  set qk := q (Fin.last d) with hqk
  set Y0 := updateDAssign U X p qk with hY0
  have hqkp : qk ≠ p := hqp _
  have hXB : IsBasic U X := hX.1.1
  have hO := hXB.1
  have hpq : Resents U X p qk := (hres p qk).2 ⟨rfl, _, rfl⟩
  have hXqk : X qk = U.a qk p := hXB.2.2.2 p qk hpq
  have honly : ∀ x y, Resents U X x y → x = p := fun x y h => ((hres x y).1 h).1
  set Xh := Function.update Y0 qk B with hXh
  have hXh_qk : Xh qk = B := Function.update_self _ _ _
  have hXh_p : Xh p = U.a p qk := by
    rw [hXh, Function.update_of_ne (Ne.symm hqkp)]; exact updD_p X hqkp
  have hXh_o : ∀ x, x ≠ p → x ≠ qk → Xh x = X x := by
    intro x hp hq; rw [hXh, Function.update_of_ne hq]; exact updD_o X hp hq
  have hY0_o : ∀ x, x ≠ p → x ≠ qk → Y0 x = X x := fun x hp hq => updD_o X hp hq
  have hY0_p : Y0 p = U.a p qk := updD_p X hqkp
  have hY0_qk : Y0 qk = ∅ := updD_qk X p qk
  -- `p` values `a_{p,q_k}` most
  have hpv : ∀ y, I.v p (U.a p y) ≤ I.v p (U.a p qk) := by
    intro y
    by_cases hy : y = p
    · subst hy; rw [a_self]; exact v_empty_le _ _
    rcases hall y with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd h hy
    · exact hmono (Fin.le_last i)
    · have hnr : ¬ Resents U X p (r j) := by
        intro h
        obtain ⟨-, i, hi⟩ := (hres p (r j)).1 h
        exact hqr i j hi.symm
      have : I.v p (U.a p (r j)) ≤ I.v p (X p) := by
        by_contra hc; exact hnr ⟨Ne.symm hy, lt_of_not_ge hc⟩
      exact le_trans this (le_of_lt hpq.2)
  -- only `q_k` may resent in `X̂`
  have hno : ∀ t, t ≠ qk → ∀ y, ¬ Resents U Xh t y := by
    intro t ht y ⟨hty, hlt⟩
    by_cases htp : t = p
    · subst htp; rw [hXh_p] at hlt; linarith [hpv y]
    · rw [hXh_o t htp ht] at hlt
      exact htp (honly t y ⟨hty, hlt⟩)
  -- `Y0` is an orientation
  have hY0O : IsOrientation I.graph Y0 := by
    have hsubX : ∀ x, x ≠ p → Y0 x ⊆ X x := by
      intro x hx
      by_cases hxq : x = qk
      · rw [hxq, hY0_qk]; exact Finset.empty_subset _
      · rw [hY0_o x hx hxq]
    have hpdisj : ∀ y, y ≠ p → Disjoint (Y0 p) (Y0 y) := by
      intro y hy
      by_cases hyq : y = qk
      · rw [hyq, hY0_qk]; exact Finset.disjoint_empty_right _
      · rw [hY0_p, hY0_o y hy hyq]
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
        apply Finset.subset_empty.1
        calc X y ∩ U.a p qk ⊆ X y ∩ I.graph.Eij p qk :=
              Finset.inter_subset_inter_left (a_sub U p qk)
          _ = ∅ := inter_empty_of_ne hO hy hyq
          _ ⊆ ∅ := le_refl _
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · by_cases hx : x = p
      · subst hx; exact hpdisj y (Ne.symm hxy)
      by_cases hy : y = p
      · subst hy; exact (hpdisj x hx).symm
      exact Finset.disjoint_of_subset_left (hsubX x hx)
        (Finset.disjoint_of_subset_right (hsubX y hy) (hO.1 hxy))
    · by_cases hx : x = p
      · subst hx; rw [hY0_p]; exact (a_sub U x qk).trans (Eij_subset_E _ _ _)
      · exact (hsubX x hx).trans (hO.2 x)
  -- the chosen bundle
  have hBform : B = ∅ ∨ (∃ j, j ≠ qk ∧ (B = U.a qk j ∨ B = U.b j qk)) ∧
      Disjoint B (allocated Y0) := by
    by_cases hc : ∃ B', FreeCandidate U Y0 qk B'
    · exact Or.inr (hB.1 hc).1
    · exact Or.inl (hB.2 hc)
  have hBdisj : Disjoint B (allocated Y0) := by
    rcases hBform with h | ⟨-, h⟩
    · rw [h]; exact Finset.disjoint_empty_left _
    · exact h
  have hBE : B ⊆ I.graph.E qk := by
    rcases hBform with h | ⟨⟨j, -, h | h⟩, -⟩
    · rw [h]; exact Finset.empty_subset _
    · rw [h]; exact (a_sub U qk j).trans (Eij_subset_E _ _ _)
    · rw [h]; exact (b_sub U j qk).trans (by rw [Eij_comm]; exact Eij_subset_E _ _ _)
  -- `X̂` is an orientation
  have hXhO : IsOrientation I.graph Xh := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · show Disjoint (Xh x) (Xh y)
      by_cases hx : x = qk
      · subst hx
        rw [hXh_qk, hXh, Function.update_of_ne (Ne.symm hxy)]
        exact disj_alloc_iff.1 hBdisj y
      by_cases hy : y = qk
      · subst hy
        rw [hXh_qk, hXh, Function.update_of_ne hxy]
        exact (disj_alloc_iff.1 hBdisj x).symm
      rw [hXh, Function.update_of_ne hx, Function.update_of_ne hy]
      exact hY0O.1 hxy
    · by_cases hx : x = qk
      · subst hx; rw [hXh_qk]; exact hBE
      · rw [hXh, Function.update_of_ne hx]; exact hY0O.2 x
  -- every agent holds at most one unit bundle
  have hamo : ∀ x, HoldsAtMostOneUnit U Xh x := by
    intro x
    by_cases hx : x = qk
    · subst hx; rw [HoldsAtMostOneUnit, HoldsExactlyOneUnit, hXh_qk]
      rcases hBform with h | ⟨⟨j, hj, h⟩, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩
    by_cases hxp : x = p
    · subst hxp; exact Or.inr ⟨qk, hqkp, Or.inl hXh_p⟩
    · have h := hX.1.2 x
      unfold HoldsAtMostOneUnit HoldsExactlyOneUnit at h ⊢
      rw [hXh_o x hxp hx]; exact h
  -- the holdings of `Y0` toward `q_k`
  have hhold : ∀ j, j ≠ qk → Holds I.graph Y0 j qk (U.a j qk) ∨
      Holds I.graph Y0 j qk (U.b qk j) ∨ Holds I.graph Y0 j qk ∅ := by
    intro j hj
    by_cases hjp : j = p
    · subst hjp; left; unfold Holds; rw [hY0_p]; exact Finset.inter_eq_left.2 (a_sub U j qk)
    · have h := (hXB.2.1 j).1 qk (Ne.symm hj)
      unfold Holds at h ⊢; rw [hY0_o j hjp hj]; exact h
  have hallocsub : allocated Y0 ⊆ allocated Xh := by
    intro g hg
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨y, hy⟩ := hg
    by_cases hyq : y = qk
    · rw [hyq, hY0_qk] at hy; simp at hy
    · exact ⟨y, by rw [hXh, Function.update_of_ne hyq]; exact hy⟩
  -- unitary
  have hUn : IsUnitary U Xh := by
    intro x
    refine ⟨fun j hj => holds_of_amo (hamo x) j hj, fun B' hB'u hB'd => ?_⟩
    by_cases hx : x = qk
    · subst hx; rw [hXh_qk]
      exact choose_le hY0O hY0_qk hhold hB B' hB'u
        (Finset.disjoint_of_subset_right hallocsub hB'd)
    · apply unit_le U x _ _ (v_empty_le _ _) B' hB'u
      intro y hy
      by_contra hc
      exact hno x hx y ⟨Ne.symm hy, lt_of_not_ge hc⟩
  -- resents of `q_k`
  have hF4 : ∀ u, Resents U Xh qk u → (Y0 u ∩ U.a qk u).Nonempty ∧ Xh u = U.a u qk := by
    intro u ⟨hne, hlt⟩
    rw [hXh_qk] at hlt
    have hnd : ¬ Disjoint (U.a qk u) (allocated Y0) := by
      intro hd
      have hc : FreeCandidate U Y0 qk (U.a qk u) := ⟨⟨u, Ne.symm hne, Or.inl rfl⟩, hd⟩
      have := (hB.1 ⟨_, hc⟩).2 _ hc
      linarith
    rw [disj_alloc_iff] at hnd
    push Not at hnd
    obtain ⟨l', hl'⟩ := hnd
    obtain ⟨g, hga, hgY⟩ := Finset.not_disjoint_iff.1 hl'
    have hgE := a_sub U qk u hga
    rcases orient_mem hY0O hgE hgY with h | h
    · rw [h, hY0_qk] at hgY; simp at hgY
    subst h
    refine ⟨⟨g, Finset.mem_inter.2 ⟨hgY, hga⟩⟩, ?_⟩
    rw [hXh, Function.update_of_ne (Ne.symm hne)]
    by_cases hup : l' = p
    · subst hup; exact hY0_p
    rw [hY0_o l' hup (Ne.symm hne)] at hgY ⊢
    rcases hX.1.2 l' with h0 | ⟨j, hj, h | h⟩
    · rw [h0] at hgY; simp at hgY
    · rw [h] at hgY ⊢
      have e := Eij_inter_eq I.graph (a_sub U l' j hgY) hgE
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (Ne.symm hne)
      · rw [h2]
    · rw [h] at hgY
      have e := Eij_inter_eq I.graph (b_sub U j l' hgY) hgE
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [h1] at hgY
        exact (Finset.disjoint_left.1 (U.disjoint qk l') hga hgY).elim
      · exact absurd h2 (Ne.symm hne)
  -- resent forest
  have hRF : ResentForest U Xh := by
    have hsrc : ∀ u w, Resents U Xh u w → u = qk := by
      intro u w h; by_contra hu; exact hno u hu w h
    refine ⟨acyc_of_rank (fun x => if x = qk then 1 else 0) ?_ ?_, ?_⟩
    · intro u w h
      have hu := hsrc u w h
      have hw : w ≠ qk := by rw [← hu]; exact Ne.symm h.1
      simp [hu, hw]
    · intro w u u' h h'; rw [hsrc u w h, hsrc u' w h']
    · intro u w h h'
      have hu := hsrc u w h
      have hw := hsrc w u h'
      exact h.1 (hu.trans hw.symm)
  have hBas : IsBasic U Xh := ⟨hXhO, hUn, hRF, fun i j h => by
    have hi : i = qk := by by_contra hi; exact hno i hi j h
    subst hi; exact (hF4 j h).2⟩
  have hH1 : IsHeightOne U Xh := ⟨hBas, fun u w z h h' => by
    have hu : u = qk := by by_contra hu; exact hno u hu w h
    have hw : w = qk := by by_contra hw; exact hno w hw z h'
    exact h.1 (hu.trans hw.symm)⟩
  refine ⟨⟨⟨hBas, hamo⟩, hH1⟩, hno, ⟨?_, hno p (Ne.symm hqkp), hXh_p, ?_⟩, ?_⟩
  · rintro ⟨u, h⟩
    by_cases hu : u = qk
    · exact h.1 hu
    · exact hno u hu qk h
  · intro j
    by_cases hj : j = qk
    · rw [hj, a_self]; exact v_empty_le _ _
    · have hnr : ¬ Resents U X qk j := fun h => hqkp (honly qk j h)
      have : I.v qk (U.a qk j) ≤ I.v qk (X qk) := by
        by_contra hc; exact hnr ⟨Ne.symm hj, lt_of_not_ge hc⟩
      rw [hXqk] at this; exact this
  · rintro i ⟨u, h⟩
    have hu : u = qk := by by_contra hu; exact hno u hu _ h
    subst hu
    have hiq : q i ≠ q (Fin.last d) := Ne.symm h.1
    obtain ⟨⟨g, hg⟩, -⟩ := hF4 (q i) h
    have hpi : Resents U X p (q i) := (hres p (q i)).2 ⟨rfl, i, rfl⟩
    rw [hY0_o (q i) (hqp i) hiq, hXB.2.2.2 p (q i) hpi] at hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
    have e := Eij_inter_eq I.graph (a_sub U (q i) p hg1) (a_sub U _ (q i) hg2)
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hiq h1
    · exact hqkp h2.symm

end EFXMultigraph.PKGEB

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r)
    (Xhat : Alloc n m) (hD : UpdateDResult U X p (q (Fin.last d)) Xhat) :
    IsSimpleHeightOne U Xhat ∧ (∀ t, t ≠ q (Fin.last d) → ∀ y, ¬ Resents U Xhat t y) ∧
    WeakMostResents U Xhat (q (Fin.last d)) p ∧ ∀ i, ¬ IsResented U Xhat (q i) :=
  EFXMultigraph.PKGEB.obsE3 I U X hX p d q l r hset Xhat hD
