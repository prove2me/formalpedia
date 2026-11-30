-- Prove2me | solution 1 for Leopoldt.zpow_independent_of_closure_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-11-28T20:58:44.304358+00:00
-- url     : https://prove2.me/submissions/4ed10f78-c439-46d3-a63c-ffbefe47d3c4

import Mathlib

open NumberField

theorem solution
    (K : Type*) [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hu : (Subgroup.closure (Set.range u)).FiniteIndex) :
    ∀ a : Fin (Units.rank K) → ℤ, (∏ i, u i ^ a i) = 1 → a = 0 := by
  classical
  let H := Subgroup.closure (Set.range u)
  haveI : H.FiniteIndex := hu
  have hpow_mem : ∀ x : (𝓞 K)ˣ, x ^ H.index ∈ H := by
    intro x
    haveI : Fintype ((𝓞 K)ˣ ⧸ H) := Fintype.ofFinite _
    have hcard : Fintype.card ((𝓞 K)ˣ ⧸ H) = H.index := by
      rw [← Nat.card_eq_fintype_card]; rfl
    have h1 : (QuotientGroup.mk x : (𝓞 K)ˣ ⧸ H) ^ H.index = 1 := by
      rw [← hcard]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  have hmem_span : ∀ x ∈ H, ∃ c : Fin (Units.rank K) → ℤ, (∏ i, u i ^ c i) = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
      simp
    | one => exact ⟨0, by simp⟩
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁⟩
      rcases ih₂ with ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hc₁, hc₂]
    | inv y _ ih =>
      rcases ih with ⟨c, hc⟩
      refine ⟨-c, ?_⟩
      simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, hc]
  let v : Fin (Units.rank K) → Units.dirichletUnitTheorem.logSpace K :=
    fun i => Units.logEmbedding K (Additive.ofMul (u i))
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    let B := (Units.basisUnitLattice K).ofZLatticeBasis ℝ (Units.unitLattice K)
    have hB_mem : ∀ j : Fin (Units.rank K), (B j : _) ∈ Submodule.span ℝ (Set.range v) := by
      intro j
      obtain ⟨c, hc⟩ := hmem_span ((Units.fundSystem K j) ^ H.index) (hpow_mem _)
      have hlog : (H.index : ℝ) • (B j : _) = ∑ i, (c i : ℝ) • v i := by
        have h1 : (B j : _) = Units.logEmbedding K (Additive.ofMul (Units.fundSystem K j)) := by
          rw [Module.Basis.ofZLatticeBasis_apply, Units.logEmbedding_fundSystem]
        rw [h1]
        have h2 : H.index • Units.logEmbedding K (Additive.ofMul (Units.fundSystem K j)) =
            Units.logEmbedding K (Additive.ofMul ((Units.fundSystem K j) ^ H.index)) := by
          rw [← map_nsmul, ofMul_pow]
        have h3 : Units.logEmbedding K (Additive.ofMul (∏ i, u i ^ c i)) =
            ∑ i, (c i : ℝ) • v i := by
          rw [ofMul_prod, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ofMul_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        rw [Nat.cast_smul_eq_nsmul, h2, ← hc, h3]
      have hidx_ne : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.index_ne_zero_of_finite)
      have hsum_mem : ∑ i, (c i : ℝ) • v i ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [← hlog] at hsum_mem
      have hsmul := Submodule.smul_mem (Submodule.span ℝ (Set.range v)) (H.index : ℝ)⁻¹ hsum_mem
      rwa [smul_smul, inv_mul_cancel₀ hidx_ne, one_smul] at hsmul
    intro x _
    rw [← B.sum_repr x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hB_mem j)
  have hfinrank : Module.finrank ℝ (Units.dirichletUnitTheorem.logSpace K) = Units.rank K := by
    have B := (Units.basisUnitLattice K).ofZLatticeBasis ℝ (Units.unitLattice K)
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hli : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by rw [Fintype.card_fin, hfinrank])
  intro a ha
  have hzero : ∑ i, (a i : ℝ) • v i = 0 := by
    have h3 : Units.logEmbedding K (Additive.ofMul (∏ i, u i ^ a i)) =
        ∑ i, (a i : ℝ) • v i := by
      rw [ofMul_prod, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ofMul_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [← h3, ha, ofMul_one, map_zero]
  have haR : ∀ i, (a i : ℝ) = 0 := Fintype.linearIndependent_iff.mp hli (fun i => (a i : ℝ)) hzero
  ext i
  exact Int.cast_eq_zero.mp (haR i)
