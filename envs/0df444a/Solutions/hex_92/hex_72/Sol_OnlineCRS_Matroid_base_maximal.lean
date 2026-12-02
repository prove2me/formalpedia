-- Prove2me | solution 1 for OnlineCRS.Matroid.base_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:20.272746+00:00
-- url     : https://prove2.me/submissions/de044be5-badb-43e4-9e00-4df05c96b35c

import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_fb.hex_e1.Def_OnlineCRS_Matroid_Polytope
set_option autoImplicit false
set_option maxHeartbeats 3000000
/- A self-contained finite polymatroid argument for the registered matroid polytope.
   Original proof developed for this submission; only Mathlib and native definitions are used. -/
namespace MaxA3bBase
open OnlineCRS.Matroid
variable {α : Type} [Fintype α] [DecidableEq α]

lemma erk_nat (M : Matroid α) (S : Set α) :
    M.eRk S = ((M.eRk S).toNat : ℕ∞) := by
  have hn : M.eRk S ≠ ⊤ :=
    (lt_of_le_of_lt (M.eRk_le_encard S) (Set.toFinite S).encard_lt_top).ne
  exact (ENat.natCast_toNat hn).symm

lemma rank_submod (M : Matroid α) (S T : Finset α) :
    rank M (S ∩ T) + rank M (S ∪ T) ≤ rank M S + rank M T := by
  have h := M.eRk_inter_add_eRk_union_le (S : Set α) (T : Set α)
  rw [← Finset.coe_inter, ← Finset.coe_union] at h
  rw [erk_nat M (↑(S ∩ T) : Set α), erk_nat M (↑(S ∪ T) : Set α),
    erk_nat M (S : Set α), erk_nat M (T : Set α)] at h
  unfold rank
  exact_mod_cast h

lemma cube (M : Matroid α) {x : α → ℝ} (hx : x ∈ matroidPolytope M) :
    x ∈ Set.Icc (0 : α → ℝ) 1 := by
  refine ⟨hx.1, ?_⟩
  intro e
  have he := M.eRk_singleton_le e
  rw [erk_nat] at he
  have hn : (M.eRk {e}).toNat ≤ 1 := by exact_mod_cast he
  have hr : rank M {e} ≤ 1 := by
    unfold rank
    simp only [Finset.coe_singleton]
    exact_mod_cast hn
  have hxe : x e ≤ rank M {e} := by simpa using hx.2 {e}
  exact hxe.trans hr

lemma eq_of_le_of_sum_le {x y : α → ℝ} (hxy : ∀ e, x e ≤ y e)
    (hs : (∑ e, y e) ≤ ∑ e, x e) : y = x := by
  have he : (∑ e, x e) = ∑ e, y e :=
    le_antisymm (Finset.sum_le_sum (fun e _ => hxy e)) hs
  have hp := (Finset.sum_eq_sum_iff_of_le (fun e (_ : e ∈ (Finset.univ : Finset α)) => hxy e)).mp he
  funext e
  exact (hp e (Finset.mem_univ e)).symm

lemma finite_positive_lower {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ F, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ F, d ≤ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨d, hd, hFd⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha0 := hf a (Finset.mem_insert_self a F)
    refine ⟨min (f a) d, lt_min ha0 hd, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hFd i hi)

lemma tight_at (M : Matroid α) (x : α → ℝ) (hx : x ∈ matroidPolytope M)
    (hmax : ∀ y ∈ matroidPolytope M, (∀ e, x e ≤ y e) → y = x) (e : α) :
    ∃ S : Finset α, e ∈ S ∧ (∑ i ∈ S, x i) = rank M S := by
  classical
  by_contra hno
  have hslack : ∀ S : Finset α, e ∈ S → 0 < rank M S - ∑ i ∈ S, x i := by
    intro S heS
    have hne : (∑ i ∈ S, x i) ≠ rank M S := fun h => hno ⟨S, heS, h⟩
    exact sub_pos.mpr (lt_of_le_of_ne (hx.2 S) hne)
  let F : Finset (Finset α) := Finset.univ.filter (fun S => e ∈ S)
  obtain ⟨d, hd, hdle⟩ := finite_positive_lower F
    (fun S => rank M S - ∑ i ∈ S, x i)
    (fun S hS => hslack S (Finset.mem_filter.mp hS).2)
  let y : α → ℝ := fun i => x i + if i = e then d else 0
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    dsimp [y]
    split_ifs <;> linarith
  have hy : y ∈ matroidPolytope M := by
    constructor
    · exact fun i => (hx.1 i).trans (hxy i)
    · intro S
      have hsum : (∑ i ∈ S, y i) = (∑ i ∈ S, x i) + if e ∈ S then d else 0 := by
        simp [y, Finset.sum_add_distrib]
      rw [hsum]
      by_cases heS : e ∈ S
      · rw [if_pos heS]
        have heF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
        have hh := hdle S heF
        linarith
      · simpa [heS] using hx.2 S
  have heq := congrFun (hmax y hy hxy) e
  dsimp [y] at heq
  simp only [ite_true] at heq
  linarith

lemma union_tight (M : Matroid α) (x : α → ℝ) (hx : x ∈ matroidPolytope M)
    (S T : Finset α) (hS : (∑ i ∈ S, x i) = rank M S)
    (hT : (∑ i ∈ T, x i) = rank M T) :
    (∑ i ∈ S ∪ T, x i) = rank M (S ∪ T) := by
  have hu := hx.2 (S ∪ T)
  have hi := hx.2 (S ∩ T)
  have hr := rank_submod M S T
  have hsum := Finset.sum_union_inter (f := x) (s₁ := S) (s₂ := T)
  linarith

lemma maximal_total (M : Matroid α) (x : α → ℝ) (hx : x ∈ matroidPolytope M)
    (hmax : ∀ y ∈ matroidPolytope M, (∀ e, x e ≤ y e) → y = x) :
    (∑ e : α, x e) = rank M Finset.univ := by
  classical
  choose S heS hS using tight_at M x hx hmax
  have hfinite : ∀ F : Finset α,
      (∑ i ∈ F.biUnion S, x i) = rank M (F.biUnion S) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [rank]
    | @insert e F he ih =>
      rw [Finset.biUnion_insert]
      exact union_tight M x hx (S e) (F.biUnion S) (hS e) ih
  have hall : (Finset.univ : Finset α).biUnion S = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro e
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, heS e⟩
  simpa [hall] using hfinite Finset.univ

lemma poly_closed (M : Matroid α) : IsClosed (matroidPolytope M) := by
  have heq : matroidPolytope M =
      (⋂ e : α, {y : α → ℝ | 0 ≤ y e}) ∩
      (⋂ S : Finset α, {y : α → ℝ | (∑ e ∈ S, y e) ≤ rank M S}) := by
    ext y
    simp [matroidPolytope]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
  · exact isClosed_iInter (fun S => isClosed_le (by fun_prop) continuous_const)

lemma exists_dominating_maximal (M : Matroid α) (x : α → ℝ) (hx : x ∈ matroidPolytope M) :
    ∃ y ∈ matroidPolytope M, (∀ e, x e ≤ y e) ∧
      ∀ z ∈ matroidPolytope M, (∀ e, y e ≤ z e) → z = y := by
  let D : Set (α → ℝ) := matroidPolytope M ∩ Set.Ici x
  have hDclosed : IsClosed D := (poly_closed M).inter isClosed_Ici
  have hDcompact : IsCompact D := isCompact_Icc.of_isClosed_subset hDclosed
    (fun y hy => cube M hy.1)
  have hDne : D.Nonempty := ⟨x, hx, (show x ≤ x from le_refl x)⟩
  obtain ⟨y, hy, hmax⟩ := hDcompact.exists_isMaxOn hDne
    (f := fun z : α → ℝ => ∑ e, z e) (by fun_prop)
  refine ⟨y, hy.1, hy.2, ?_⟩
  intro z hz hyz
  have hzD : z ∈ D := ⟨hz, fun e => (hy.2 e).trans (hyz e)⟩
  exact eq_of_le_of_sum_le hyz (hmax hzD)

end MaxA3bBase

open OnlineCRS.Matroid

open OnlineCRS.Matroid

/-- arXiv:1508.00142v2, §2.1.1, p. 11, first paragraph, second sentence: the base polytope `P_B` is the
set of all maximal vectors of `P_F`, and every point of `P_F` lies coordinatewise below a point of `P_B`
(which is what makes it "safe to assume that `x ∈ b · P_B`"). -/
theorem solution {α : Type} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) :
    basePolytope M =
        {x | x ∈ matroidPolytope M ∧
          ∀ y ∈ matroidPolytope M, (∀ e, x e ≤ y e) → y = x} ∧
      ∀ x ∈ matroidPolytope M, ∃ y ∈ basePolytope M, ∀ e, x e ≤ y e := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro y hy hxy
      apply MaxA3bBase.eq_of_le_of_sum_le hxy
      rw [hx.2]
      exact hy.2 Finset.univ
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, MaxA3bBase.maximal_total M x hx hmax⟩
  · intro x hx
    obtain ⟨y, hy, hxy, hmax⟩ := MaxA3bBase.exists_dominating_maximal M x hx
    exact ⟨y, ⟨hy, MaxA3bBase.maximal_total M y hy hmax⟩, hxy⟩



