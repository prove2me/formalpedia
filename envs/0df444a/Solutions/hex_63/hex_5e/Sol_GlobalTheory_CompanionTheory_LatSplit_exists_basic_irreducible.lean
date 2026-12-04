-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatSplit.exists_basic_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:46:09.210888+00:00
-- url     : https://prove2.me/submissions/a7109a5b-9099-4431-849b-df0f225950e3

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
variable {O N : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N]
namespace GlobalTheory.CompanionTheory.LatSplit
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ)
    (ht : ∀ (a : O) (n : N), a ≠ 0 → a • n = 0 → n = 0) :
    ∃ P : Submodule O N, Module.Free O P ∧ (∀ n, ∃ p ∈ P, ∃ z, n = p + ϖ • z) ∧
      ∀ n, ϖ • n ∈ P → n ∈ P := by
  classical
  let I : Ideal O := Ideal.span {ϖ}
  haveI hI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  letI : Field (O ⧸ I) := Ideal.Quotient.field I
  let B := Module.Basis.ofVectorSpace (O ⧸ I) (N ⧸ (I • ⊤ : Submodule O N))
  let q : N →ₗ[O] N ⧸ (I • ⊤ : Submodule O N) := Submodule.mkQ _
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hmem : ∀ x : N, x ∈ (I • ⊤ : Submodule O N) ↔ ∃ z, x = ϖ • z := by
    intro x
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, trivial, rfl⟩
  choose e he using fun j => hq (B j)
  have hstar : ∀ (s : Finset _) (g : _ → O), (∑ i ∈ s, g i • e i) ∈ (I • ⊤ : Submodule O N) →
      ∀ i ∈ s, ϖ ∣ g i := by
    intro s g h i hi
    have h0 : q (∑ i ∈ s, g i • e i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 h
    rw [map_sum] at h0
    have h1 : ∑ i ∈ s, (Ideal.Quotient.mk I (g i)) • B i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, he]
      rfl
    have h2 := linearIndependent_iff'.1 B.linearIndependent s _ h1 i hi
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  have hall : ∀ (s : Finset _) (t : ℕ) (g : _ → O), (∑ i ∈ s, g i • e i) = 0 → ∀ i ∈ s, ϖ ^ t ∣ g i := by
    intro s t
    induction t with
    | zero => simp
    | succ t ih =>
      intro g h i hi
      have h1 := hstar s g (by rw [h]; exact Submodule.zero_mem _)
      have h2 : ∀ i, ∃ g', i ∈ s → g i = ϖ * g' := fun i => by
        by_cases hi : i ∈ s
        · obtain ⟨g', hg'⟩ := h1 i hi
          exact ⟨g', fun _ => hg'⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose g' hg' using h2
      have h3 : ∑ i ∈ s, g' i • e i = 0 := by
        refine ht ϖ _ hϖ.ne_zero ?_
        rw [Finset.smul_sum, ← h]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hg' i hi, mul_smul]
      rw [hg' i hi, pow_succ']
      exact mul_dvd_mul_left _ (ih g' h3 i hi)
  have hli : LinearIndependent O e := by
    refine linearIndependent_iff'.2 fun s g h i hi => ?_
    by_contra hne
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hϖ
    have h1 := hall s (n + 1) g h i hi
    have h2 : ϖ ^ n * ϖ ∣ ϖ ^ n * 1 := by
      rw [← pow_succ, mul_one, ← hu]
      exact Dvd.dvd.mul_right h1 _
    exact hϖ.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)).1 h2))
  refine ⟨Submodule.span O (Set.range e), Module.Free.of_basis (Module.Basis.span hli), ?_, ?_⟩
  · intro n
    have h1 : q n ∈ Submodule.span O (Set.range B) := by
      rw [← Submodule.restrictScalars_span O (O ⧸ I) Ideal.Quotient.mk_surjective, Submodule.restrictScalars_mem,
        B.span_eq]
      trivial
    have h2 : Set.range B = q '' Set.range e := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j => (he j).symm)
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨p, hp, hpq⟩ := h1
    have h3 : n - p ∈ (I • ⊤ : Submodule O N) := (Submodule.Quotient.eq _).1 hpq.symm
    obtain ⟨z, hz⟩ := (hmem _).1 h3
    exact ⟨p, hp, z, by rw [← hz]; abel⟩
  · intro n hn
    obtain ⟨f, hf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hn
    have h1 := hstar f.support f (by
      have : (∑ i ∈ f.support, f i • e i) = ϖ • n := hf
      rw [this]
      exact (hmem _).2 ⟨n, rfl⟩)
    have h2 : ∀ i, ∃ g', i ∈ f.support → f i = ϖ * g' := fun i => by
      by_cases hi : i ∈ f.support
      · obtain ⟨g', hg'⟩ := h1 i hi
        exact ⟨g', fun _ => hg'⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose g' hg' using h2
    have h3 : n - ∑ i ∈ f.support, g' i • e i = 0 := by
      refine ht ϖ _ hϖ.ne_zero ?_
      have : ϖ • ∑ i ∈ f.support, g' i • e i = ϖ • n := by
        rw [Finset.smul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hf
        change ϖ • g' i • e i = f i • e i
        rw [hg' i hi, mul_smul]
      rw [smul_sub, this, sub_self]
    rw [sub_eq_zero.1 h3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.LatSplit
