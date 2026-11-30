-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:42:43.296845+00:00
-- url     : https://prove2.me/submissions/5492b330-4baa-4c4a-8ca0-84c3b2559ffc

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
private theorem eigen_finset_eq_zero_of_injective_embeddings {ι : Type} [DecidableEq ι] (τ : ι → (K₀ →ₐ[Qp] LL))
    (hτ : Function.Injective τ) (s : Finset ι) : ∀ (x : ι → V ⊗[Qp] B),
    (∀ i ∈ s, ∀ c, Formalism.WeaklyAdmissibleFiltrations.mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c (x i) = τ i c • x i) →
    ∑ i ∈ s, x i = 0 → ∀ i ∈ s, x i = 0 := by
  induction s using Finset.induction_on with
  | empty => intro x _ _ i hi; simp at hi
  | @insert j s hj ih =>
    intro x hx hs
    rw [Finset.sum_insert hj] at hs
    have h2 : ∑ i ∈ s, x i = -x j := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hs
    have key : ∀ c, ∀ i ∈ s, (τ i c - τ j c) • x i = 0 := by
      intro c
      apply ih (fun i => (τ i c - τ j c) • x i)
      · intro i hi c'
        rw [map_smul, hx i (Finset.mem_insert_of_mem hi) c', smul_comm]
      · have h1 := congrArg (Formalism.WeaklyAdmissibleFiltrations.mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c) hs
        rw [map_add, map_sum, map_zero, hx j (Finset.mem_insert_self j s) c,
          Finset.sum_congr rfl (fun i hi => hx i (Finset.mem_insert_of_mem hi) c)] at h1
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h2, smul_neg, sub_neg_eq_add, add_comm]
        exact h1
    have hs0 : ∀ i ∈ s, x i = 0 := by
      intro i hi
      have hij : τ i ≠ τ j := fun h => hj (by rw [← hτ h]; exact hi)
      obtain ⟨c, hc⟩ : ∃ c, τ i c ≠ τ j c := by
        by_contra hne
        push_neg at hne
        exact hij (AlgHom.ext hne)
      exact (smul_eq_zero.mp (key c i hi)).resolve_left (sub_ne_zero.mpr hc)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_eq_zero hs0, add_zero] at hs
      exact hs
    · exact hs0 i hi
end Formalism.MainNotions.N.Ln03.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {ι : Type} [Fintype ι] (τ : ι → (K₀ →ₐ[Qp] LL)) (hτ : Function.Injective τ)
    (x : ι → V ⊗[Qp] B)
    (hx : ∀ i c, mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c (x i) = τ i c • x i)
    (hs : ∑ i, x i = 0) (i : ι) : x i = 0 := by
  classical
  exact eigen_finset_eq_zero_of_injective_embeddings τ hτ Finset.univ x (fun i _ c => hx i c) hs i (Finset.mem_univ i)
end Formalism.MainNotions.N.Ln03.Pf
