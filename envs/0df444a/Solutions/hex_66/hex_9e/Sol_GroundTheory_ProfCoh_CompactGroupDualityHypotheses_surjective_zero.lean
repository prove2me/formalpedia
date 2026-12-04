-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.surjective_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:15:51.595592+00:00
-- url     : https://prove2.me/submissions/d359b4d3-3773-4c1f-91b7-b782403b49a4

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_7e.hex_e7.Thm_P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3
import Theorems.hex_b6.hex_ac.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_finite_D
import Theorems.hex_e7.hex_b9.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_nsmul_D
import Theorems.hex_5a.hex_98.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_exists_devissage
import Theorems.hex_fc.hex_79.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_injective_zero
import Theorems.hex_0b.hex_6d.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_exists_devissage
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D
import Theorems.hex_03.hex_6a.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_injective_zero
import Theorems.hex_40.hex_50.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_nsmul_D
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_94.hex_e8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_zero
import Theorems.hex_69.hex_ea.Thm_GroundTheory_ProfCoh_compactDualityMap_cohomologyMap
import Theorems.hex_90.hex_6d.Thm_GroundTheory_ProfCoh_dualMap_comp
import Theorems.hex_12.hex_9a.Thm_GroundTheory_ProfCoh_dualShortComplex_shortExact
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) :
    Function.Surjective (compactDualityMap φ D (rfl : 0 + 3 = 3) t M) := by
  have := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  have hsurj : Function.Surjective (compactCohomologyResMap φ (dualMap D i) 3).hom := by
    intro y
    have : Subsingleton (compactCohomologyRes φ (dualRep D Q) 4) :=
      H.subsingleton_four (dualRep D Q) (nsmul_dualRep_eq_zero H.nsmul_D)
    exact (ShortComplex.moduleCat_exact_iff _).1 (compactRes_exact₃ φ hT 3) y
      (Subsingleton.elim _ _)
  intro l
  obtain ⟨v, hv⟩ := (hI (rfl : 0 + 3 = 3)).2
    (l.comp (compactCohomologyResMap φ (dualMap D i) 3).hom.toAddMonoidHom)
  have hpv : (cohomologyMap p 0).hom v = 0 := by
    apply (injective_iff_map_eq_zero _).1 (H.injective_zero Q hnQ)
    ext y
    rw [compactDualityMap_cohomologyMap φ D (rfl : 0 + 3 = 3) t p v y, hv]
    change l ((compactCohomologyResMap φ (dualMap D p) 3 ≫
      compactCohomologyResMap φ (dualMap D i) 3).hom y) = 0
    rw [← compactCohomologyResMap_comp, ← dualMap_comp, w, dualMap_zero,
      compactCohomologyResMap_zero]
    exact map_zero l
  obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS 0) v hpv
  refine ⟨m, ?_⟩
  ext y
  obtain ⟨z, rfl⟩ := hsurj y
  rw [← compactDualityMap_cohomologyMap φ D (rfl : 0 + 3 = 3) t i m z]
  change compactDualityMap φ D (rfl : 0 + 3 = 3) t I ((cohomologyMap S.f 0).hom m) z = _
  rw [hm, hv]
  rfl
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
