-- Prove2me | solution 1 for EFXMultigraph.caseD_E5_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:22:02.484078+00:00
-- url     : https://prove2.me/submissions/e664a29c-c62f-405d-9433-2aaa4e93620c

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_ba.hex_d0.Thm_EFXMultigraph_observation_E_3
import Theorems.hex_91.hex_fc.Thm_EFXMultigraph_lemma_7_5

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

/-- Update D before `Choose`, computed from the raw table `a`. -/
noncomputable def updDR {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (p qk : Fin n) : Alloc n m :=
  Function.update (Function.update X p (a p qk)) qk ∅

/-- Update D (with `Choose` computed by `choose_poly`) followed by a parametrised
polynomial-time construction. -/
lemma updD4 {P₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (h2 : PolyTimeEFXFrom4 P₂) :
    PolyTimeEFXFrom4 (fun n m I U X p qk h k =>
      ∀ Xhat, UpdateDResult U X p qk Xhat → P₂ n m I U Xhat h k p qk) := by
  obtain ⟨C, pc, hC⟩ := choose_poly
  obtain ⟨A2, p2, hA2⟩ := h2
  refine ⟨fun n m Γ a b X p qk h k => OracleProg.bind (C n m Γ a b (updDR a X p qk) qk)
      (fun B => A2 n m Γ a b (Function.update (updDR a X p qk) qk B) h k p qk),
    pc + p2, fun n m I U X p qk h k hI hP => ?_⟩
  obtain ⟨hch, hcq⟩ := hC n m I U (updDR U.a X p qk) qk
  have hP2 := hP (Function.update (updDR U.a X p qk) qk _) ⟨_, hch, rfl⟩
  obtain ⟨he, hq⟩ := hA2 n m I U _ h k p qk hI hP2
  refine ⟨by simpa using he, ?_⟩
  simp only [OracleProg.queries_bind, Polynomial.eval_add]
  omega

end EFXMultigraph.PKGEB
namespace EFXMultigraph.PKGEB

open EFXMultigraph

variable {n m : ℕ}

/-- The free unit bundle of `E_{y,h}` that agent `y` may take when `y` holds nothing. -/
noncomputable def padB (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (h y : Fin n) : Finset (Fin m) :=
  if X h ∩ Γ.Eij h y = a h y then b h y else a y h

/-- Padding toward the hub `h`: every agent `y ≠ h` holding nothing and not (formally) holding a
unit bundle receives the free unit bundle of `E_{y,h}`. -/
noncomputable def padH (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (h : Fin n) : Alloc n m :=
  fun y => if X y = ∅ ∧ ¬ (∃ j, j ≠ y ∧ (X y = a y j ∨ X y = b j y)) ∧ y ≠ h then
    padB Γ a b X h y else X y

section Pad

variable {I : MultigraphInstance n m} {U : UnitBundles I}

lemma padH_cases (X : Alloc n m) (h y : Fin n) :
    padH I.graph U.a U.b X h y = X y ∨
      (X y = ∅ ∧ ¬ HoldsExactlyOneUnit U X y ∧ y ≠ h ∧
        padH I.graph U.a U.b X h y = padB I.graph U.a U.b X h y) := by
  unfold padH
  split_ifs with hc
  · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
  · exact Or.inl rfl

lemma padH_of_heo (X : Alloc n m) (h y : Fin n) (hh : HoldsExactlyOneUnit U X y) :
    padH I.graph U.a U.b X h y = X y := by
  rcases padH_cases (U := U) X h y with e | ⟨-, hn, -⟩
  · exact e
  · exact absurd hh hn

lemma padB_form (X : Alloc n m) (h y : Fin n) :
    padB I.graph U.a U.b X h y = U.a y h ∨ padB I.graph U.a U.b X h y = U.b h y := by
  unfold padB; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma padB_sub (X : Alloc n m) (h y : Fin n) : padB I.graph U.a U.b X h y ⊆ I.graph.Eij y h := by
  rcases padB_form (U := U) X h y with e | e <;> rw [e]
  · exact a_sub U y h
  · rw [Eij_comm]; exact b_sub U h y

lemma padH_heo (X : Alloc n m) {h y : Fin n} (hyh : y ≠ h) (hamo : HoldsAtMostOneUnit U X y) :
    HoldsExactlyOneUnit U (padH I.graph U.a U.b X h) y := by
  by_cases hh : HoldsExactlyOneUnit U X y
  · unfold HoldsExactlyOneUnit; rw [padH_of_heo X h y hh]; exact hh
  · have hy : X y = ∅ := by
      rcases hamo with e | e
      · exact e
      · exact absurd e hh
    have e : padH I.graph U.a U.b X h y = padB I.graph U.a U.b X h y := by
      unfold padH; rw [if_pos ⟨hy, hh, hyh⟩]
    refine ⟨h, Ne.symm hyh, ?_⟩
    rw [e]; exact padB_form X h y

lemma padB_free {X : Alloc n m} (hO : IsOrientation I.graph X) {h y : Fin n}
    (hU : UnitaryFor U X h) (hyh : y ≠ h) (hy : X y = ∅) :
    Disjoint (padB I.graph U.a U.b X h y) (allocated X) := by
  unfold padB
  split_ifs with hc
  · apply unalloc_of hO (b_sub U h y)
    · rw [Finset.disjoint_left]; intro g hgb hgX
      have : g ∈ U.a h y := by rw [← hc]; exact Finset.mem_inter.2 ⟨hgX, b_sub U h y hgb⟩
      exact Finset.disjoint_left.1 (U.disjoint h y) this hgb
    · rw [hy]; exact Finset.disjoint_empty_right _
  · apply unalloc_of hO (a_sub U y h)
    · rw [hy]; exact Finset.disjoint_empty_right _
    · rw [Finset.disjoint_left]; intro g hga hgX
      have hgE : g ∈ I.graph.Eij h y := by rw [Eij_comm]; exact a_sub U y h hga
      have hm : g ∈ X h ∩ I.graph.Eij h y := Finset.mem_inter.2 ⟨hgX, hgE⟩
      rcases hU.1 y hyh with e | e | e
      · exact hc e
      · have : X h ∩ I.graph.Eij h y = U.b y h := e
        rw [this] at hm
        exact Finset.disjoint_left.1 (U.disjoint y h) hga hm
      · have : X h ∩ I.graph.Eij h y = ∅ := e
        rw [this] at hm; simp at hm

lemma padB_unit (X : Alloc n m) {h y : Fin n} (hyh : y ≠ h) :
    U.IsUnit (padB I.graph U.a U.b X h y) := by
  rcases padB_form (U := U) X h y with e | e <;> rw [e]
  · exact isUnit_a hyh
  · exact isUnit_b (Ne.symm hyh)

lemma padH_val {X : Alloc n m} (hB : IsBasic U X) (h y : Fin n) :
    I.v y (padH I.graph U.a U.b X h y) = I.v y (X y) := by
  rcases padH_cases (U := U) X h y with e | ⟨he, -, hyh, e⟩
  · rw [e]
  · rw [e]
    apply le_antisymm
    · exact (hB.2.1 y).2 _ (padB_unit X hyh) (padB_free hB.1 (hB.2.1 h) hyh he)
    · rw [he]; exact v_empty_le _ _

lemma padH_resents {X : Alloc n m} (hB : IsBasic U X) (h : Fin n) :
    Resents U (padH I.graph U.a U.b X h) = Resents U X := by
  funext y z
  apply propext
  unfold Resents
  rw [padH_val hB h y]

lemma padH_isResented {X : Alloc n m} (hB : IsBasic U X) (h w : Fin n) :
    IsResented U (padH I.graph U.a U.b X h) w ↔ IsResented U X w := by
  unfold IsResented; rw [padH_resents hB h]

lemma padH_sub (X : Alloc n m) (h y : Fin n) : X y ⊆ padH I.graph U.a U.b X h y := by
  rcases padH_cases (U := U) X h y with e | ⟨he, -⟩
  · rw [e]
  · rw [he]; exact Finset.empty_subset _

lemma padH_alloc_sub (X : Alloc n m) (h : Fin n) :
    allocated X ⊆ allocated (padH I.graph U.a U.b X h) := by
  intro g hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, padH_sub (U := U) X h y hy⟩

lemma padH_sho {X : Alloc n m} (hS : IsSimpleHeightOne U X) (h : Fin n) :
    IsSimpleHeightOne U (padH I.graph U.a U.b X h) := by
  have hB := hS.1.1
  have hO := hB.1
  set Y := padH I.graph U.a U.b X h with hY
  have hR : Resents U Y = Resents U X := padH_resents hB h
  have hdisj : IsAllocation Y := by
    intro y z hyz
    show Disjoint (Y y) (Y z)
    rcases padH_cases (U := U) X h y with ey | ⟨hey, -, hyh, ey⟩ <;>
    rcases padH_cases (U := U) X h z with ez | ⟨hez, -, hzh, ez⟩
    · rw [hY, ey, ez]; exact hO.1 hyz
    · rw [hY, ey, ez]
      exact (disj_alloc_iff.1 (padB_free hO (hB.2.1 h) hzh hez) y).symm
    · rw [hY, ey, ez]
      exact disj_alloc_iff.1 (padB_free hO (hB.2.1 h) hyh hey) z
    · rw [hY, ey, ez]
      have h1 : padB I.graph U.a U.b X h y ⊆ I.graph.Eij h y := by
        rw [Eij_comm]; exact padB_sub X h y
      have h2 : padB I.graph U.a U.b X h z ⊆ I.graph.Eij h z := by
        rw [Eij_comm]; exact padB_sub X h z
      exact Finset.disjoint_of_subset_left h1
        (Finset.disjoint_of_subset_right h2 (Eij_disj I.graph h hyz))
  have hsubE : ∀ y, Y y ⊆ I.graph.E y := by
    intro y
    rcases padH_cases (U := U) X h y with ey | ⟨-, -, -, ey⟩
    · rw [hY, ey]; exact hO.2 y
    · rw [hY, ey]; exact (padB_sub X h y).trans (Eij_subset_E I.graph y h)
  have hamo : ∀ y, HoldsAtMostOneUnit U Y y := by
    intro y
    by_cases hyh : y = h
    · subst hyh
      unfold HoldsAtMostOneUnit HoldsExactlyOneUnit
      rcases padH_cases (U := U) X y y with e | ⟨-, -, hne, -⟩
      · rw [hY, e]; exact hS.1.2 y
      · exact absurd rfl hne
    · exact Or.inr (padH_heo X hyh (hS.1.2 y))
  have hun : ∀ y, UnitaryFor U Y y := by
    intro y
    refine ⟨fun j hj => holds_of_amo (hamo y) j hj, ?_⟩
    intro B hBu hBd
    have hBd' : Disjoint B (allocated X) :=
      Finset.disjoint_of_subset_right (padH_alloc_sub (U := U) X h) hBd
    rw [hY, padH_val hB h y]
    exact (hB.2.1 y).2 B hBu hBd'
  have hBY : IsBasic U Y := by
    refine ⟨⟨hdisj, hsubE⟩, hun, ?_, ?_⟩
    · unfold ResentForest; rw [hR]; exact hB.2.2.1
    · intro i j hij
      rw [hR] at hij
      have e := hB.2.2.2 i j hij
      have hheo : HoldsExactlyOneUnit U X j := ⟨i, hij.1, Or.inl e⟩
      show Y j = U.a j i
      rw [hY, padH_of_heo X h j hheo, e]
  refine ⟨⟨hBY, hamo⟩, hBY, ?_⟩
  intro u w z h1 h2
  rw [hR] at h1 h2
  exact hS.2.2 u w z h1 h2

/-- Lemma 7.5 after padding toward `t = h`. -/
lemma pad75 : PolyTimeEFXFrom4 (fun n m I U X h _ _ _ =>
    IsSimpleHeightOne U X ∧ ∃ s, s ≠ h ∧ ¬ IsResented U X s ∧ ¬ IsResented U X h ∧
      (padH I.graph U.a U.b X h s = U.a s h ∨ padH I.graph U.a U.b X h s = U.b h s) ∧
      ∀ y, ¬ Resents U X s y) := by
  obtain ⟨A, pA, hA⟩ := lemma_7_5
  refine ⟨fun n m Γ a b X h _ _ _ => A n m Γ a b (padH Γ a b X h), pA,
    fun n m I U X h _ _ _ hI hP => ?_⟩
  obtain ⟨hS, s, hsh, hsr, hhr, hsf, hsn⟩ := hP
  have hB := hS.1.1
  apply hA n m I U _ hI
  refine ⟨(padH_sho hS h).2, s, h, ⟨hsh, (padH_isResented hB h s).not.2 hsr,
    (padH_isResented hB h h).not.2 hhr, hsf⟩, fun x hx => padH_heo X hx (hS.1.2 x), ?_⟩
  rw [padH_resents hB h]; exact hsn

end Pad

end EFXMultigraph.PKGEB
namespace EFXMultigraph.PKGEB

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma updD_other {X Xh : Alloc n m} {p qk x : Fin n} (hD : UpdateDResult U X p qk Xh)
    (hp : x ≠ p) (hq : x ≠ qk) : Xh x = X x := by
  obtain ⟨B, -, rfl⟩ := hD
  rw [Function.update_of_ne hq]
  unfold updateDAssign; rw [Function.update_of_ne hq, Function.update_of_ne hp]

/-- The resent relation after Update D does not depend on the tie-breaking of `Choose`. -/
lemma updD_resents_eq {X X1 X2 : Alloc n m} {p qk : Fin n} (h1 : UpdateDResult U X p qk X1)
    (h2 : UpdateDResult U X p qk X2) : Resents U X1 = Resents U X2 := by
  obtain ⟨B1, hB1, rfl⟩ := h1
  obtain ⟨B2, hB2, rfl⟩ := h2
  have hv : I.v qk B1 = I.v qk B2 := by
    by_cases hc : ∃ B', FreeCandidate U (updateDAssign U X p qk) qk B'
    · exact le_antisymm ((hB2.1 hc).2 _ (hB1.1 hc).1) ((hB1.1 hc).2 _ (hB2.1 hc).1)
    · rw [hB1.2 hc, hB2.2 hc]
  funext x y
  apply propext
  unfold Resents
  by_cases hx : x = qk
  · subst hx; rw [Function.update_self, Function.update_self, hv]
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]

end EFXMultigraph.PKGEB

open EFXMultigraph EFXMultigraph.PKGEB in
theorem solution : PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          ¬ CaseDE5Prop U X p d q l r := by
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom.or pad75.exists (updD4 pad75).exists) ?_
  rintro n m I U X hI ⟨hD, p, d, q, l, r, hset, hE5⟩
  have hS := hD.1
  have hXB := hS.1.1
  have hset' := hset
  obtain ⟨-, -, hqp, hrp, hqr, hall, hres, -, -⟩ := hset'
  set qk := q (Fin.last d) with hqk
  have hqkp : qk ≠ p := hqp _
  have honly : ∀ x y, Resents U X x y → x = p := fun x y h => ((hres x y).1 h).1
  have hpnr : ¬ IsResented U X p := by
    rintro ⟨u, hu⟩
    obtain ⟨-, i, hi⟩ := (hres u p).1 hu
    exact hqp i hi.symm
  have hqres : ∀ i, IsResented U X (q i) := fun i => ⟨p, (hres p (q i)).2 ⟨rfl, i, rfl⟩⟩
  unfold CaseDE5Prop at hE5
  by_cases hC1 : ∀ x, ¬ IsResented U X x → x ≠ p → X x = U.a x qk
  · -- the second part of the E.5 conclusion fails
    have hC2 : ¬ ∀ Xhat, UpdateDResult U X p qk Xhat →
        (∀ j, Resents U Xhat qk (r j)) ∧ Resents U Xhat qk p := fun h => hE5 ⟨hC1, h⟩
    push Not at hC2
    obtain ⟨X0, hX0, hfail⟩ := hC2
    right
    refine ⟨p, qk, qk, qk, fun Xhat hXhat => ?_⟩
    have hRR : Resents U Xhat = Resents U X0 := updD_resents_eq hXhat hX0
    obtain ⟨hSh, hno, hW, hqnr⟩ := observation_E_3 I hI U X hS p d q l r hset Xhat hXhat
    have hnr : ∀ w, ¬ Resents U Xhat qk w → ¬ IsResented U Xhat w := by
      rintro w hw ⟨u, hu⟩
      by_cases huq : u = qk
      · rw [huq] at hu; exact hw hu
      · exact hno u huq w hu
    have hqknr : ¬ IsResented U Xhat qk := hqnr (Fin.last d)
    refine ⟨hSh, ?_⟩
    by_cases hallr : ∀ j, Resents U X0 qk (r j)
    · have hnp : ¬ Resents U Xhat qk p := by rw [hRR]; exact hfail hallr
      refine ⟨p, Ne.symm hqkp, hnr p hnp, hqknr, Or.inl ?_, hno p (Ne.symm hqkp)⟩
      rw [padH_of_heo Xhat qk p ⟨qk, hqkp, Or.inl hW.2.2.1⟩]; exact hW.2.2.1
    · push Not at hallr
      obtain ⟨j, hj⟩ := hallr
      have hjq : r j ≠ qk := Ne.symm (hqr _ j)
      have hXr : Xhat (r j) = U.a (r j) qk := by
        rw [updD_other hXhat (hrp j) hjq]
        apply hC1 _ _ (hrp j)
        rintro ⟨u, hu⟩
        obtain ⟨-, i, hi⟩ := (hres u (r j)).1 hu
        exact hqr i j hi.symm
      have hnrj : ¬ Resents U Xhat qk (r j) := by rw [hRR]; exact hj
      refine ⟨r j, hjq, hnr _ hnrj, hqknr, Or.inl ?_, hno _ hjq⟩
      rw [padH_of_heo Xhat qk (r j) ⟨qk, Ne.symm hjq, Or.inl hXr⟩]; exact hXr
  · push Not at hC1
    obtain ⟨x, hxnr, hxp, hxa⟩ := hC1
    have hxq : x ≠ qk := fun e => hxnr (e ▸ hqres (Fin.last d))
    have hxs : ∀ y, ¬ Resents U X x y := fun y h => hxp (honly x y h)
    by_cases heo : HoldsExactlyOneUnit U X x
    · obtain ⟨w, hwx, hw⟩ := heo
      by_cases hwr : IsResented U X w
      · -- `x` holds a unit bundle toward some `q_i`: Update D, then Lemma 7.5
        obtain ⟨u, hu⟩ := hwr
        obtain ⟨-, i, rfl⟩ := (hres u w).1 hu
        right
        refine ⟨p, qk, q i, q i, fun Xhat hXhat => ?_⟩
        obtain ⟨hSh, hno, -, hqnr⟩ := observation_E_3 I hI U X hS p d q l r hset Xhat hXhat
        have hXx : Xhat x = X x := updD_other hXhat hxp hxq
        refine ⟨hSh, x, Ne.symm hwx, ?_, hqnr i, ?_, hno x hxq⟩
        · rintro ⟨u', hu'⟩
          have hu'q : u' = qk := by by_contra hc; exact hno u' hc x hu'
          subst hu'q
          have := hSh.1.1.2.2.2 _ x hu'
          rw [hXx] at this
          exact hxa this
        · rw [padH_of_heo Xhat (q i) x ⟨q i, hwx, by rw [hXx]; exact hw⟩, hXx]; exact hw
      · -- support pair `(x, w)` in `X`
        left
        refine ⟨w, w, w, w, hS, x, Ne.symm hwx, hxnr, hwr, ?_, hxs⟩
        rw [padH_of_heo X w x ⟨w, hwx, hw⟩]; exact hw
    · -- `x` holds nothing: pad toward `p`
      left
      refine ⟨p, p, p, p, hS, x, hxp, hxnr, hpnr, ?_, hxs⟩
      have hx0 : X x = ∅ := by
        rcases hS.1.2 x with e | e
        · exact e
        · exact absurd e heo
      have e : padH I.graph U.a U.b X p x = padB I.graph U.a U.b X p x := by
        unfold padH; rw [if_pos ⟨hx0, heo, hxp⟩]
      rw [e]; exact padB_form X p x
