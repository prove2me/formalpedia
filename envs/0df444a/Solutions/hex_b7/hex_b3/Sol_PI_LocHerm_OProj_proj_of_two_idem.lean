-- Prove2me | solution 1 for PI.LocHerm.OProj.proj_of_two_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:46:39.764342+00:00
-- url     : https://prove2.me/submissions/ae580b4b-35a2-4996-8581-24936597193c

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
import Theorems.hex_32.hex_6d.Thm_PI_LocHerm_OProj_proj_of_idem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {A R Q : Type*} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup Q] [Module R Q]
variable (A)
namespace PI.LocHerm.OProj
theorem _root_.solution [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite R Q] (e : R)
    (hee : e * e = e)
    (he : ∀ x : R, ∃ a : A, x * e = algebraMap A R a * e)
    (he' : ∀ x : R, ∃ a : A, x * (1 - e) = algebraMap A R a * (1 - e))
    (htf : ∀ (a : A) (q : Q), a ≠ 0 → algebraMap A R a • q = 0 → q = 0) :
    Module.Projective R Q := by
  have key : ∀ f : R, f * f = f → (∀ x : R, ∃ a : A, x * f = algebraMap A R a * f) →
      Module.Projective R (LinearMap.range (f • LinearMap.id : Q →ₗ[R] Q)) := by
    intro f hff hf
    refine proj_of_idem A f hf ?_ ?_
    · rintro ⟨_, q, rfl⟩
      apply Subtype.ext
      show f • (f • LinearMap.id : Q →ₗ[R] Q) q = (f • LinearMap.id : Q →ₗ[R] Q) q
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hff]
    · rintro a ⟨w, hw⟩ ha h
      apply Subtype.ext
      exact htf a w ha (congrArg Subtype.val h)
  have := key e hee he
  have := key (1 - e) (by linear_combination hee) he'
  refine Module.Projective.of_split
    (LinearMap.prod (e • LinearMap.id : Q →ₗ[R] Q).rangeRestrict
      ((1 - e) • LinearMap.id : Q →ₗ[R] Q).rangeRestrict)
    ((LinearMap.range (e • LinearMap.id : Q →ₗ[R] Q)).subtype.coprod
      (LinearMap.range ((1 - e) • LinearMap.id : Q →ₗ[R] Q)).subtype)
    (LinearMap.ext fun q => ?_)
  change (e • LinearMap.id : Q →ₗ[R] Q) q + ((1 - e) • LinearMap.id : Q →ₗ[R] Q) q = q
  simp only [LinearMap.smul_apply, LinearMap.id_apply, ← add_smul, add_sub_cancel, one_smul]
end PI.LocHerm.OProj
