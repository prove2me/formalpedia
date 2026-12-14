-- Prove2me | solution 1 for ShapleyScarf.CoreExistence.core_point_has_realizable_core_majorant
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:40.874525+00:00
-- url     : https://prove2.me/submissions/5cd9f812-777a-47ac-a809-bb5baad3caaf

import Mathlib
import Definitions.hex_69.hex_c5.Def_ShapleyScarf_Balanced_MarketGame
import Definitions.hex_2e.hex_0d.Def_ShapleyScarf_TopTrading_Market
import Definitions.hex_48.hex_f7.Def_ShapleyScarf_CoreExistence_payoffCore
import Definitions.hex_53.hex_0d.Def_ShapleyScarf_CoreExistence_assignmentPayoff

open ShapleyScarf.Balanced ShapleyScarf.CoreExistence

section
variable {N : Type*} [Fintype N] [DecidableEq N]
  {A : N → N → ℝ} {S : Finset N} {x y : N → ℝ}

private lemma realizeGrand (hx : x ∈ marketGame A Finset.univ) :
    ∃ σ : N → N, Function.Bijective σ ∧ ∀ i, x i ≤ A i (σ i) := by
  obtain ⟨P, ⟨⟨h01, hcol, _, _⟩, hrow⟩, hacc⟩ := hx
  have h : ∀ j, ∃ i, P i j = 1 := by
    intro j
    by_contra! hn
    have hz : ∑ i, P i j = 0 :=
      Finset.sum_eq_zero fun i _ => (h01 i j).resolve_right (hn i)
    exact zero_ne_one (hz.symm.trans (hcol j (Finset.mem_univ _)))
  choose f hf using h
  have hinj : Function.Injective f := by
    intro j k he
    by_contra hne
    have hk : P (f j) k = 1 := he.symm ▸ hf k
    have hle : ∑ l ∈ ({j, k} : Finset N), P (f j) l ≤ 1 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) ?_) (hrow (f j))
      intro l _ _
      rcases h01 (f j) l with hl | hl <;> simp [hl]
    norm_num [hne, hf j, hk] at hle
  let e : N ≃ N := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, e.symm.bijective, fun i => ?_⟩
  have hi : P i (e.symm i) = 1 := by
    have h' : P (e (e.symm i)) (e.symm i) = 1 := hf _
    rwa [e.apply_symm_apply] at h'
  have ha := hacc i (e.symm i)
  by_contra hn
  norm_num [hi, acceptableMatrix, hn] at ha

private lemma feasibleReshuffle (τ : N → N) (hm : ∀ i ∈ S, τ i ∈ S)
    (hi : Set.InjOn τ (S : Set N)) (hval : ∀ i ∈ S, x i ≤ A i (τ i)) :
    x ∈ marketGame A S := by
  let P : Matrix N N ℝ := fun i j => if i ∈ S ∧ τ i = j then 1 else 0
  refine ⟨P, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    by_cases h : i ∈ S ∧ τ i = j <;> simp [P, h]
  · intro j hj
    have hs : Set.SurjOn τ (S : Set N) (S : Set N) :=
      Finset.surjOn_of_injOn_of_card_le τ (fun {i} h => hm i h) hi le_rfl
    obtain ⟨i, hsi, rfl⟩ := hs hj
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [P, show i ∈ S from hsi]
    · intro k _ hne
      exact if_neg fun h => hne (hi h.1 hsi h.2)
  · intro i hni j
    simp [P, hni]
  · intro j hnj i
    exact if_neg fun h : i ∈ S ∧ τ i = j => hnj (h.2 ▸ hm i h.1)
  · intro i
    by_cases h : i ∈ S <;> simp [P, h]
  · intro i j
    by_cases h : i ∈ S ∧ τ i = j
    · obtain ⟨hs, rfl⟩ := h
      simp [P, acceptableMatrix, hs, hval i hs]
    · simp only [P, if_neg h, acceptableMatrix]
      split <;> simp

private lemma lowerInterior (hxy : x ≤ y) (hy : y ∈ interior (marketGame A S)) :
    x ∈ interior (marketGame A S) := by
  let F : (N → ℝ) → (N → ℝ) := fun z => z + (y - x)
  have hc : Continuous F := continuous_id.add continuous_const
  have hsub : F ⁻¹' interior (marketGame A S) ⊆ marketGame A S := by
    intro z hz
    obtain ⟨P, hp, ha⟩ := interior_subset (show F z ∈ interior (marketGame A S) from hz)
    refine ⟨P, hp, fun i j => (ha i j).trans ?_⟩
    have hzle : z i ≤ F z i := le_add_of_nonneg_right (sub_nonneg.mpr (hxy i))
    unfold acceptableMatrix
    split
    · next h => simp [h.1, hzle.trans h.2]
    · split <;> simp
  apply interior_maximal hsub (isOpen_interior.preimage hc)
  change F x ∈ interior (marketGame A S)
  simpa [F, add_comm] using hy

end

theorem solution
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (A : N → N → ℝ) (x : N → ℝ)
    (hx : x ∈ payoffCore (ShapleyScarf.Balanced.marketGame A)) :
    ∃ σ : N → N, Function.Bijective σ ∧
      (∀ i : N, x i ≤ assignmentPayoff A σ i) ∧
      assignmentPayoff A σ ∈ payoffCore (ShapleyScarf.Balanced.marketGame A) ∧
      ShapleyScarf.TopTrading.IsCoreAllocation A σ := by
  obtain ⟨σ, hb, hle⟩ := realizeGrand hx.1
  have hcore : assignmentPayoff A σ ∈ payoffCore (marketGame A) := by
    refine ⟨feasibleReshuffle σ (fun i _ => Finset.mem_univ _) hb.1.injOn
      (fun i _ => le_rfl), ?_⟩
    intro h
    obtain ⟨S, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hs, hint⟩ := Set.mem_iUnion.mp h
    exact hx.2 (Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hs, lowerInterior hle hint⟩⟩)
  refine ⟨σ, hb, hle, hcore, hb, ?_⟩
  rintro ⟨S, τ, hs, hm, hi, hstrict⟩
  apply hcore.2
  refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hs, ?_⟩⟩
  let U := ⋂ i ∈ S, {z : N → ℝ | z i < A i (τ i)}
  have hopen : IsOpen U :=
    isOpen_biInter_finset fun i _ => isOpen_lt (continuous_apply i) continuous_const
  have hsub : U ⊆ marketGame A S := by
    intro z hz
    refine feasibleReshuffle τ hm hi fun i hsi => ?_
    exact le_of_lt (Set.mem_iInter.mp (Set.mem_iInter.mp hz i) hsi)
  apply interior_maximal hsub hopen
  exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hsi => hstrict i hsi
