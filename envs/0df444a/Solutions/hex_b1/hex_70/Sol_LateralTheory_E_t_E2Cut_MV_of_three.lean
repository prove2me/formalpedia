-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.MV_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:58.675498+00:00
-- url     : https://prove2.me/submissions/b32f79c3-382b-4b98-9958-dffecfc34108

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Theorems.hex_c8.hex_34.Thm_LateralTheory_E_MayerVietorisSequence_pull_hom_inv
import Theorems.hex_3a.hex_66.Thm_LateralTheory_E_MayerVietorisSequence_pull_inv_hom
import Theorems.hex_24.hex_76.Thm_P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668
import Theorems.hex_8d.hex_05.Thm_LateralTheory_E_MayerVietorisSequence_comp_sq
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory.E.MayerVietorisSequence
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution (hS : MVSpc) (hC : OpenCov) (hP : SchPB) : LateralTheory.E.t_E2Cut.MV := by
  classical
  intro hyp R _ F
  obtain ⟨d, hex, hnat⟩ := hS hyp.a1 R F
  refine ⟨fun {U V X} f g n => if h : Cover2 R (sch.map f) (sch.map g) then
    have := hP f g; (d _ _ h n).comp (pull R (inv (pullbackComparison sch f g)) F n) else 0, ?_, ?_⟩
  · intro U V X f g _ _ hcov n
    have := hP f g
    have h := hC R f g hcov
    obtain ⟨h1, h2, h3⟩ := hex (sch.map f) (sch.map g) h n
    have hf : sch.map (pullback.fst f g) = pullbackComparison sch f g ≫ pullback.fst _ _ :=
      (pullbackComparison_comp_fst _ _ _).symm
    have hg : sch.map (pullback.snd f g) = pullbackComparison sch f g ≫ pullback.snd _ _ :=
      (pullbackComparison_comp_snd _ _ _).symm
    simp only [dif_pos h, AddMonoidHom.comp_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      rw [hf, hg, pull_comp, pull_comp] at hab
      exact (h1 a b).1 (pull_inj_of_iso' R _ F n hab)
    · intro w
      rw [h2]
      constructor
      · rintro ⟨a, b, hab⟩
        refine ⟨a, b, ?_⟩
        rw [hf, hg, pull_comp, pull_comp, ← map_sub, ← hab, pull_hom_inv]
      · rintro ⟨a, b, rfl⟩
        refine ⟨a, b, ?_⟩
        rw [hf, hg, pull_comp, pull_comp, ← map_sub, pull_inv_hom]
    · intro x
      rw [h3]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨pull R (pullbackComparison sch f g) F n c, by rw [pull_inv_hom]⟩
      · rintro ⟨w, rfl⟩
        exact ⟨_, rfl⟩
  · intro U V X U' V' X' f g f' g' _ _ _ _ hcov hcov' u v p hu hv n w
    have := hP f g; have := hP f' g'
    have h := hC R f g hcov
    have h' := hC R f' g' hcov'
    simp only [dif_pos h, dif_pos h', AddMonoidHom.comp_apply]
    have hu' : sch.map f ≫ sch.map p = sch.map u ≫ sch.map f' := by rw [← Functor.map_comp, hu, Functor.map_comp]
    have hv' : sch.map g ≫ sch.map p = sch.map v ≫ sch.map g' := by rw [← Functor.map_comp, hv, Functor.map_comp]
    rw [hnat (sch.map f) (sch.map g) (sch.map f') (sch.map g') (sch.map p) (sch.map u) (sch.map v) hu' hv' h h' n,
      ← pull_comp, ← pull_comp, comp_sq hP f g f' g' u v p hu hv hu' hv']
end LateralTheory.E.t_E2Cut
