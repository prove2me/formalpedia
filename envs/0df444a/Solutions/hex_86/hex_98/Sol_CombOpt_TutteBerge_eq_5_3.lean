-- Prove2me | solution 1 for CombOpt.TutteBerge.eq_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:23:58.488258+00:00
-- url     : https://prove2.me/submissions/9a01a397-433f-4085-be40-f8045aceaef8

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_49.hex_ba.Def_CombOpt_TutteBerge_Multigraph_matchingNumber
import Definitions.hex_75.hex_b1.Def_CombOpt_TutteBerge_Multigraph_tutteBergeBound
import Definitions.hex_b4.hex_13.Def_CombOpt_TutteBerge_Multigraph_IsInessential

/-!
Informal proof. Suppose `ν(G) = ½(|V| − oc(G \ A) + |A|)`, `v ∈ A`, and `M` is a maximum matching
(`|M| = ν(G)`) that does not cover `v`. Refine the proof of (5.1):
1. Fibre count: `#exposed(M) = |V| − 2|M|`; a node set in which every node is covered by an
   `M`-edge with both ends in the set has even size.
2. Every odd component `C` of `G \ A` has a node that is exposed, or is matched by an `M`-edge to
   a node `w ∈ A`; such a `w` is covered by `M`.
3. Sending `C` to that node is injective, with image in `exposed(M) ∪ {w ∈ A : w covered}`. The
   second set misses `v`, so `oc(G \ A) ≤ |V| − 2|M| + |A| − 1`, i.e.
   `ν(G) = |M| ≤ ½(|V| − oc + |A|) − ½`, contradicting the equality.
-/

open CombOpt.TutteBerge

namespace TBEq53Aux

variable {V E : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V E) (M : Set E)

open Classical in
/-- Fibre count: if every node of `S` is covered by an `M`-edge whose ends lie in `S`, then
`#S` is twice the number of such edges. -/
lemma card_eq_two_mul [Fintype E] [DecidableEq E] (hM : G.IsMatching M) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ e ∈ M, x ∈ G.ends e ∧ ∀ y ∈ G.ends e, y ∈ S) :
    S.card = 2 * (Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)).card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · symm
    rw [Finset.card_empty, mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact Or.inr fun e _ h => (Finset.notMem_empty _ (h.2 _ (Sym2.out_fst_mem (G.ends e))))
  have : Nonempty E := ⟨(hS x0 hx0).choose⟩
  choose! f hfM hfx hfS using hS
  set t := Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)
  have hmaps : ∀ x ∈ S, f x ∈ t := fun x hx => by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hfM x hx, hfS x hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ t, (S.filter (fun x => f x = e)).card = 2 := by
    intro e he
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have : S.filter (fun x => f x = e) = (G.ends e).toFinset := by
      ext x
      simp only [Finset.mem_filter, Sym2.mem_toFinset]
      constructor
      · rintro ⟨hx, rfl⟩
        exact hfx x hx
      · intro hx
        have hxS := he.2 x hx
        exact ⟨hxS, hM.2 _ (hfM x hxS) _ he.1 x (hfx x hxS) hx⟩
    rw [this, Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he.1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]


end TBEq53Aux

open TBEq53Aux in
theorem solution {V E : Type*} [Finite V] [Finite E] (G : Multigraph V E) (A : Set V)
    (hA : (G.matchingNumber : ℚ) = G.tutteBergeBound A) :
    ∀ v ∈ A, ¬ G.IsInessential v := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  rintro v hvA ⟨M, ⟨hM, hMmax⟩, hvM⟩
  set S := {n : ℕ | ∃ M : Set E, G.IsMatching M ∧ M.ncard = n}
  have hSne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  have hSfin : S.Finite := by
    apply (Set.finite_Iic (Nat.card E)).subset
    rintro n ⟨M, -, rfl⟩
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ M)
  have hν : G.matchingNumber = M.ncard :=
    le_antisymm (csSup_le hSne (by rintro n ⟨N, hN, rfl⟩; exact hMmax N hN))
      (le_csSup hSfin.bddAbove ⟨M, hM, rfl⟩)
  -- covered / exposed nodes
  let cov : V → Prop := fun x => ∃ e ∈ M, x ∈ G.ends e
  let exposed : Finset V := Finset.univ.filter (fun x => ¬ cov x)
  have hcovcard : (Finset.univ.filter cov).card = 2 * M.ncard := by
    rw [card_eq_two_mul G M hM _ (fun x hx => by
      obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨e, he, hxe, fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hy⟩⟩)]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_filter, and_iff_left_iff_imp]
    exact fun he y hy => ⟨e, he, hy⟩
  have hexp : exposed.card + 2 * M.ncard = Fintype.card V := by
    rw [← hcovcard, add_comm]
    exact Finset.card_filter_add_card_filter_not cov
  -- each odd component has a witness in `exposed ∪ A`
  set H := (G.deleteNodes A).toSimple
  let P : H.ConnectedComponent → V → Prop := fun C x =>
    (∃ h : x ∉ A, (⟨x, h⟩ : {v // v ∉ A}) ∈ C.supp ∧ ¬ cov x) ∨
      (x ∈ A ∧ ∃ v : {v // v ∉ A}, v ∈ C.supp ∧ ∃ e ∈ M, v.1 ∈ G.ends e ∧ x ∈ G.ends e)
  let Acov : Finset V := A.toFinset.filter cov
  have hwit : ∀ C ∈ H.oddComponents, ∃ x, x ∈ exposed ∪ Acov ∧ P C x := by
    intro C hC
    by_contra hno
    push Not at hno
    -- every node of `C` is covered by an `M`-edge with both ends in `C`
    let T : Finset V := Finset.univ.filter (fun x => ∃ h : x ∉ A, (⟨x, h⟩ : {v // v ∉ A}) ∈ C.supp)
    have hT : ∀ x ∈ T, ∃ e ∈ M, x ∈ G.ends e ∧ ∀ y ∈ G.ends e, y ∈ T := by
      intro x hx
      obtain ⟨hxA, hxC⟩ := (Finset.mem_filter.mp hx).2
      by_cases hcx : cov x
      · obtain ⟨e, he, hxe⟩ := hcx
        refine ⟨e, he, hxe, ?_⟩
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hxe
        have hwx : w ≠ x := by
          rintro rfl
          exact hM.1 e he (hw ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have hwA : w ∉ A := by
          intro hwA
          have hwe : w ∈ G.ends e := hw ▸ Sym2.mem_mk_right x w
          exact hno w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hwA, e, he, hwe⟩))
            (Or.inr ⟨hwA, ⟨x, hxA⟩, hxC, e, he, hxe, hwe⟩)
        have hall : ∀ v ∈ G.ends e, v ∉ A := by
          intro v hv
          rw [hw, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        have hadj : H.Adj ⟨x, hxA⟩ ⟨w, hwA⟩ := by
          simp only [H, Multigraph.toSimple, SimpleGraph.fromRel_adj]
          refine ⟨fun h => hwx (congrArg Subtype.val h).symm, Or.inl ⟨⟨e, hall⟩, ?_⟩⟩
          apply ((Sym2.mem_and_mem_iff fun h => hwx (congrArg Subtype.val h).symm).mp _)
          simp only [Multigraph.deleteNodes, Sym2.mem_pmap_iff]
          exact ⟨⟨x, hxe, rfl⟩, ⟨w, hw ▸ Sym2.mem_mk_right x w, rfl⟩⟩
        have hwC : (⟨w, hwA⟩ : {v // v ∉ A}) ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxC ⊢
          rw [← hxC]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
        intro y hy
        rw [hw, Sym2.mem_iff] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA, hwC⟩
      · exact absurd (Or.inl ⟨hxA, hxC, hcx⟩) (hno x (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩)))
    have hTcard := card_eq_two_mul G M hM T hT
    have hCodd : Odd C.supp.ncard := hC
    have hTC : T.card = C.supp.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2.2
      · intro a b _ _ h
        exact congrArg Subtype.val h
      · intro v hv
        exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hv⟩, rfl⟩
    rw [← hTC, hTcard] at hCodd
    exact (Nat.not_even_iff_odd.mpr hCodd) (even_two_mul _)
  choose φ hφmem hφP using hwit
  have hsame : ∀ C₁ C₂ : H.ConnectedComponent, ∀ x, P C₁ x → P C₂ x → C₁ = C₂ := by
    intro C₁ C₂ x p₁ p₂
    have same : ∀ v : {v // v ∉ A}, v ∈ C₁.supp → v ∈ C₂.supp → C₁ = C₂ := by
      intro v hv₁ hv₂
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₁ hv₂
      rw [← hv₁, hv₂]
    rcases p₁ with ⟨hxA, hx₁, -⟩ | ⟨hxA, v₁, hv₁, e₁, he₁, hve₁, hxe₁⟩ <;>
      rcases p₂ with ⟨hxA', hx₂, -⟩ | ⟨hxA', v₂, hv₂, e₂, he₂, hve₂, hxe₂⟩
    · exact same _ hx₁ hx₂
    · exact absurd hxA' hxA
    · exact absurd hxA hxA'
    · have he : e₁ = e₂ := hM.2 e₁ he₁ e₂ he₂ x hxe₁ hxe₂
      subst he
      have hne₁ : v₁.1 ≠ x := fun h => v₁.2 (h ▸ hxA)
      have hne₂ : v₂.1 ≠ x := fun h => v₂.2 (h ▸ hxA)
      have h1 := (Sym2.mem_and_mem_iff hne₁).mp ⟨hve₁, hxe₁⟩
      rw [h1, Sym2.mem_iff] at hve₂
      have hv : v₂ = v₁ := by
        rcases hve₂ with h | h
        · exact Subtype.ext h
        · exact absurd h hne₂
      exact same v₁ hv₁ (hv ▸ hv₂)
  let ψ : H.oddComponents → (exposed ∪ Acov : Finset V) :=
    fun C => ⟨φ C.1 C.2, hφmem C.1 C.2⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq
    have hx : φ C₁ h₁ = φ C₂ h₂ := congrArg Subtype.val heq
    have p₂ := hφP C₂ h₂
    rw [← hx] at p₂
    exact Subtype.ext (hsame C₁ C₂ _ (hφP C₁ h₁) p₂)
  have hoc : (G.deleteNodes A).oddComponentCount ≤ exposed.card + Acov.card := by
    have := Nat.card_le_card_of_injective ψ hψ
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at this
    calc (G.deleteNodes A).oddComponentCount = H.oddComponents.ncard := rfl
      _ ≤ _ := this
      _ ≤ exposed.card + Acov.card := Finset.card_union_le _ _
  have hAcov : Acov.card + 1 ≤ A.ncard := by
    have hsub : Acov ⊆ A.toFinset.erase v := fun x hx => by
      obtain ⟨hxA, hcx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hvM (by subst h; exact hcx), hxA⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hvA)] at h1
    have hpos : 0 < A.toFinset.card := Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hvA⟩
    rw [Set.ncard_eq_toFinset_card']
    omega
  rw [Multigraph.tutteBergeBound, hν, Nat.card_eq_fintype_card] at hA
  have h1 : ((G.deleteNodes A).oddComponentCount : ℚ) + 1 ≤ exposed.card + A.ncard := by
    exact_mod_cast (show (G.deleteNodes A).oddComponentCount + 1 ≤ exposed.card + A.ncard by omega)
  have h2 : (exposed.card : ℚ) + 2 * M.ncard = Fintype.card V := by exact_mod_cast hexp
  linarith
