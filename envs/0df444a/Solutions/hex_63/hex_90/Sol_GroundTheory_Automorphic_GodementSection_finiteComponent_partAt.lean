-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.finiteComponent_partAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:57.543267+00:00
-- url     : https://prove2.me/submissions/3d6d0352-663d-483c-aafe-bf4b2d6ed822

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_66.hex_66.Thm_GroundTheory_Automorphic_GodementSection_partAt_apply
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle



set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) (w : HeightOneSpectrum (𝓞 K)) :
    finiteComponent w (partAt S b) = if w ∈ S then finiteComponent w b else 1 := by
  rw [partAt_apply, map_prod]
  split_ifs with hw
  · rw [Finset.prod_eq_single w (fun u _ huw ↦ finiteComponent_finiteUnitsSingle_of_ne
      (Ne.symm huw) _) (fun h ↦ absurd hw h), finiteComponent_finiteUnitsSingle]
  · refine Finset.prod_eq_one fun u hu ↦ finiteComponent_finiteUnitsSingle_of_ne ?_ _
    rintro rfl
    exact hw hu
end GroundTheory.Automorphic.GodementSection
