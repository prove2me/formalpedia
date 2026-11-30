-- Prove2me | solution 1 for LateralTheory.E.FiniteChartSurjPf.nak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:56.473515+00:00
-- url     : https://prove2.me/submissions/6b303ac9-8e16-4784-9c49-7f928b755096

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.FiniteChartSurjPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (hI : I ≤ Ideal.jacobson ⊥)
    (φ : A' →ₐ[A] A ⧸ I) (S : Subalgebra A A') [Module.Finite A S] (e : S) (he : IsIdempotentElem e)
    (heP : ∀ p ∈ RingHom.ker (φ.comp S.val), e * p ∈ I.map (algebraMap A S)) :
    ∀ s : S, ∃ a : A, s * e = algebraMap A S a * e := by
  let f : S →ₗ[A] S := LinearMap.mulRight A e
  have hMfg : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map f
  have hle : LinearMap.range f ≤ Submodule.span A {e} ⊔ I • LinearMap.range f := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) (φ s.1)
    have hp : s - algebraMap A S b ∈ RingHom.ker (φ.comp S.val) := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hb]; exact sub_self _
    have h1 : e * (s - algebraMap A S b) ∈ I • (⊤ : Submodule A S) := by
      rw [Ideal.smul_top_eq_map]; exact heP _ hp
    have h2 : f (e * (s - algebraMap A S b)) ∈ I • LinearMap.range f := by
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'']; exact Submodule.mem_map_of_mem h1
    rw [Submodule.mem_sup]
    refine ⟨b • e, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e), _, h2, ?_⟩
    simp only [f, LinearMap.mulRight_apply, Algebra.smul_def]
    have h3 : e * e = e := he
    linear_combination (s - algebraMap A S b) * h3
  intro s
  have hs := Submodule.le_of_le_smul_of_le_jacobson_bot hMfg hI hle ⟨s, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨a, by rw [← Algebra.smul_def, ha]; rfl⟩
end LateralTheory.E.FiniteChartSurjPf
