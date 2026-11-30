-- Prove2me | solution 1 for LateralTheory.E.LSurjChartPf.graphPatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:21.13235+00:00
-- url     : https://prove2.me/submissions/579beef6-dba2-45e6-947c-5ef50fcd4cdf

import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Theorems.hex_a7.hex_c8.Thm_LateralTheory_E_LSurjChartPf_bij_iff
import Theorems.hex_aa.hex_79.Thm_LateralTheory_E_LSurjChartPf_fg_sup
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.LSurjChartPf
theorem _root_.solution : GraphPatch := by
  intro A _ I A' _ _ φ H
  classical
  let T : Set A' := {h | ∃ S' : Subalgebra A A', S'.toSubmodule.FG ∧ h ∈ S' ∧ ∀ x : A', ∃ m : ℕ, h ^ m * x ∈ S'}
  have htop : Ideal.span T ⊔ RingHom.ker φ = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨S', hfg, r, hr, hb⟩ := H q hq.isPrime (le_trans le_sup_right hle)
    exact hr (hle (Ideal.mem_sup_left (Ideal.subset_span ⟨S', hfg, r.2, (bij_iff S' r).mp hb⟩)))
  have h1 : (1 : A') ∈ Ideal.span T ⊔ RingHom.ker φ := by rw [htop]; trivial
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, hsT, hys⟩ := Submodule.mem_span_finite_of_mem_span hy
  obtain ⟨c, -, hc⟩ := (Submodule.mem_span_finset).mp hys
  have hT : ∀ h ∈ s, ∃ S' : Subalgebra A A', S'.toSubmodule.FG ∧ h ∈ S' ∧
      ∀ x : A', ∃ m : ℕ, h ^ m * x ∈ S' := fun h hh => hsT hh
  choose! Sh hfg hmem hx using hT
  choose! m hm using hx
  choose a ha using fun h : A' => Ideal.Quotient.mk_surjective (I := I) (φ (c h))
  let S := s.sup Sh
  have hS : ∀ h ∈ s, h ∈ S := fun h hh => (Finset.le_sup (f := Sh) hh) (hmem h hh)
  let f : A' → S := fun h => if hh : h ∈ S then ⟨algebraMap A A' (a h) * h, S.mul_mem (S.algebraMap_mem _) hh⟩ else 0
  have hf : ∀ h ∈ s, (f h : A') = algebraMap A A' (a h) * h := fun h hh => by simp [f, hS h hh]
  let r : S := ∑ h ∈ s, f h
  have hr : (r : A') = ∑ h ∈ s, algebraMap A A' (a h) * h := by
    show S.val (∑ h ∈ s, f h) = _
    rw [map_sum]
    exact Finset.sum_congr rfl hf
  refine ⟨S, fg_sup s Sh hfg, r, ?_, ?_⟩
  · have : φ r.1 = 1 := by
      rw [hr, map_sum]
      have e1 : φ y = 1 := by
        have : φ k = 0 := hk
        rw [← map_one φ, ← hyk, map_add, this, add_zero]
      rw [← e1, ← hc, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul, AlgHom.commutes, smul_eq_mul, map_mul]
      simp [Ideal.Quotient.algebraMap_eq, ha]
    rw [this]; exact isUnit_one
  · rw [bij_iff]
    intro x
    let n := s.sup (fun h => m h x)
    have hpow : ∀ h ∈ s, h ^ n * x ∈ S := fun h hh => by
      have hle : m h x ≤ n := Finset.le_sup (f := fun h => m h x) hh
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact S.mul_mem (S.pow_mem (hS h hh) _) ((Finset.le_sup (f := Sh) hh) (hm h hh x))
    let K : Ideal S :=
      { carrier := {z | z.1 * x ∈ S}
        add_mem' := fun {u v} hu hv => by
          simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul] at *; exact S.add_mem hu hv
        zero_mem' := by simp
        smul_mem' := fun u v hv => by
          simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at *
          exact S.mul_mem u.2 hv }
    have hspan : Ideal.span ((fun h => f h ^ (n + 1)) '' (s : Set A')) ≤ K := by
      rw [Ideal.span_le]
      rintro _ ⟨h, hh, rfl⟩
      show ((f h ^ (n + 1) : S) : A') * x ∈ S
      rw [SubmonoidClass.coe_pow, hf h hh, mul_pow, mul_assoc]
      refine S.mul_mem (S.pow_mem (S.algebraMap_mem _) _) ?_
      rw [pow_succ', mul_assoc]; exact S.mul_mem (hS h hh) (hpow h hh)
    exact ⟨s.card * n + 1, by
      have := hspan (Ideal.sum_pow_mem_span_pow s f n)
      simpa [K, r] using this⟩
end LateralTheory.E.LSurjChartPf
