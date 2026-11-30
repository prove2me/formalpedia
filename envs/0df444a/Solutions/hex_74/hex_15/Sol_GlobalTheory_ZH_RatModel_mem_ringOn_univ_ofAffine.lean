-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.mem_ringOn_univ_ofAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:57.689637+00:00
-- url     : https://prove2.me/submissions/f16b01c7-a8d1-430b-9106-7d15514b8a00

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
variable (M)
variable (o Ω) (A : Type) [CommRing A] [IsDomain A] [Algebra o A] [Algebra.FiniteType o A] [Algebra A Ω]
  [IsScalarTower o A Ω] [IsFractionRing A Ω]
variable {o Ω A}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {x : Ω} :
    x ∈ (ofAffine o Ω A).ringOn Set.univ ↔ x ∈ (algebraMap A Ω).range := by
  constructor
  · intro hx
    have hU : ((⊤ : (ofAffine o Ω A).Z.Opens) : Set (ofAffine o Ω A).Z).Nonempty :=
      ⟨(⊥ : PrimeSpectrum A), trivial⟩
    have hx' : x ∈ (ofAffine o Ω A).ringOn ((⊤ : (ofAffine o Ω A).Z.Opens) : Set (ofAffine o Ω A).Z) := by
      rwa [TopologicalSpace.Opens.coe_top]
    obtain ⟨f, rfl⟩ := (mem_ringOn_iff_exists hU).1 hx'
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).hom f, ?_⟩
    exact ((valF_eq_valR _ _ _).trans (valR_global_eq_algebraMap_gammaSpecIso (L := Ω) (B := A) f)).symm
  · rintro ⟨a, rfl⟩
    exact mem_ringOn.2 fun z _ => algebraMap_mem_O_ofAffine z a
end GlobalTheory.ZH.RatModel
