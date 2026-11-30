-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_local_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:58.03654+00:00
-- url     : https://prove2.me/submissions/ecfc7cba-9a54-44ac-842c-117eef6204ed

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (S : Type*) [CommRing S] [IsDomain S] [Algebra A S]
    [IsLocalization.AtPrime S p] [UniqueFactorizationMonoid S]
    {q : Ideal A} [q.IsPrime] (hqp : q ≤ p) (hq : q.height = 1) :
    ∃ a ∈ q, (∀ b ∈ q, ∃ c : A, ∃ t : A, t ∉ p ∧ b * t = a * c) ∧
      ∀ q' : Ideal A, q'.IsPrime → q' ≤ p → q'.height = 1 → a ∈ q' → q' = q := by
  have hdisj : ∀ q' : Ideal A, q' ≤ p → Disjoint (p.primeCompl : Set A) (q' : Set A) :=
    fun q' h => Set.disjoint_left.mpr fun x hx hq' => hx (h hq')
  have hQ : (q.map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl S q ‹_› (hdisj q hqp)
  have hQc : (q.map (algebraMap A S)).under A = q :=
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S ‹q.IsPrime› (hdisj q hqp)
  have hQh : (q.map (algebraMap A S)).height = 1 := by
    rw [IsLocalization.height_map_of_disjoint p.primeCompl q (hdisj q hqp), hq]
  obtain ⟨π, hπ⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQh).principal
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl π
  have hQa : q.map (algebraMap A S) = Ideal.span {algebraMap A S a} := by
    dsimp only at hπ
    rw [hπ]
    change Ideal.span {IsLocalization.mk' S a s} = _
    rw [IsLocalization.mk'_eq_mul_mk'_one,
      Ideal.span_singleton_mul_right_unit ((IsLocalization.AtPrime.isUnit_mk'_iff S p 1 s).mpr
        p.primeCompl.one_mem)]
  have hinj : Function.Injective (algebraMap A S) :=
    IsLocalization.injective S p.primeCompl_le_nonZeroDivisors
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← hQc, Ideal.under, Ideal.mem_comap, hQa]
    exact Ideal.mem_span_singleton_self _
  · intro b hb
    have hbQ : algebraMap A S b ∈ q.map (algebraMap A S) := Ideal.mem_map_of_mem _ hb
    rw [hQa, Ideal.mem_span_singleton'] at hbQ
    obtain ⟨z, hz⟩ := hbQ
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    refine ⟨c, t, t.2, hinj ?_⟩
    rw [map_mul, map_mul, ← hz, mul_comm (IsLocalization.mk' S c t), mul_assoc,
      IsLocalization.mk'_spec, mul_comm]
  · intro q' hq' hq'p hq'h haq'
    have hQ' : (q'.map (algebraMap A S)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl S q' hq' (hdisj q' hq'p)
    have hQ'h : (q'.map (algebraMap A S)).height = 1 := by
      rw [IsLocalization.height_map_of_disjoint p.primeCompl q' (hdisj q' hq'p), hq'h]
    have hle : q.map (algebraMap A S) ≤ q'.map (algebraMap A S) := by
      rw [hQa, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ haq'
    have : (q.map (algebraMap A S)).FiniteHeight := by
      simp [Ideal.finiteHeight_iff, hQh]
    have heq := Ideal.eq_of_le_of_height_le _ hle (by rw [hQh, hQ'h])
    rw [← hQc, heq, IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S hq'
      (hdisj q' hq'p)]
end GroundTheory.Arith.SchemeCoh
