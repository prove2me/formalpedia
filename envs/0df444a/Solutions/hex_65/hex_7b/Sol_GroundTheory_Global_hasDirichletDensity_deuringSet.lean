-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_deuringSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:20.87349+00:00
-- url     : https://prove2.me/submissions/bb96629d-fdad-436a-a5ff-97985d210db3

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_8d.hex_22.Thm_GroundTheory_Global_finite_setOf_ramificationIdx_ne_one
import Theorems.hex_b1.hex_96.Thm_GroundTheory_Global_hasDirichletDensity_iff_of_subset_of_isBoundedUnder
import Theorems.hex_ee.hex_6b.Thm_GroundTheory_Global_hasDirichletDensity_inter_degreeOnePrimes_iff
import Theorems.hex_b4.hex_02.Thm_GroundTheory_Global_hasDirichletDensity_setOf_arithFrobAt_eq
import Theorems.hex_11.hex_b2.Thm_GroundTheory_Global_isBoundedUnder_primeIdealZetaSum_of_finite
import Theorems.hex_bb.hex_a3.Thm_GroundTheory_Global_isMulCommutative_gal_fixedField_zpowers
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_Global_natCard_gal_fixedField_zpowers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) :
    (deuringSet σ).HasDirichletDensity (1 / orderOf σ) := by
  have := isMulCommutative_gal_fixedField_zpowers σ
  have hab := hasDirichletDensity_setOf_arithFrobAt_eq (K := fixedField (Subgroup.zpowers σ))
    (L := L) (galFixedZpowers σ)
  rw [natCard_gal_fixedField_zpowers] at hab
  have h1 := (hasDirichletDensity_inter_degreeOnePrimes_iff K _ _).2 hab
  refine (hasDirichletDensity_iff_of_subset_of_isBoundedUnder ?_
    (isBoundedUnder_primeIdealZetaSum_of_finite
      (((finite_setOf_ramificationIdx_ne_one K L).image
        (HeightOneSpectrum.under (𝓞 (fixedField (Subgroup.zpowers σ))))).subset ?_)) _).2 h1
  · intro u hu
    refine ⟨fun w hw ↦ ⟨?_, (hu.2 w hw).2⟩, hu.1⟩
    have h := Ideal.ramificationIdx_tower (R := 𝓞 K) u.asIdeal w.asIdeal
    rw [(hu.2 w hw).1] at h
    exact (mul_eq_one.1 h.symm).2
  · rintro u ⟨⟨hab, hdeg⟩, hnot⟩
    by_contra hu
    refine hnot ⟨hdeg, fun w hw ↦ ⟨?_, (hab w hw).2⟩⟩
    by_contra he
    exact hu ⟨w, he, HeightOneSpectrum.ext hw.over.symm⟩
end GroundTheory.Global
