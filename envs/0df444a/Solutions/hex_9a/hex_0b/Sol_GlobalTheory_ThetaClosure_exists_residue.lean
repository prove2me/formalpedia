-- Prove2me | solution 1 for GlobalTheory.ThetaClosure.exists_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:43:32.873158+00:00
-- url     : https://prove2.me/submissions/cdc21e35-79c7-475b-9804-cb9da0fb2c66

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDiscreteValuationRingOfMemClosureCBis
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfIsIntegralImageStatement
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ConeClosureArcOfIntegralImageReductionStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTraitSpecialisationOfMemClosureThetaPoints
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosure
open GlobalTheory.ThetaCharts GlobalTheory.LevCover
namespace GlobalTheory.ThetaClosure
theorem _root_.solution {W C : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [NormedField C] [IsUltrametricDist C]
    [Algebra (FractionRing W) C] (h : CExt W (IsLocalRing.maximalIdeal W) C) :
    ∃ (S : ValuationSubring C) (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (res : S →+* κ) (j : W →+* S),
      (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) ∧ (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) ∧
      ∀ w, (j w : C) = algebraMap (FractionRing W) C (algebraMap W _ w) := by
  let S := (NormedField.valuation (K := C)).valuationSubring
  have hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact Iff.rfl
  refine ⟨S, AlgebraicClosure (IsLocalRing.ResidueField S), inferInstance, inferInstance,
    (algebraMap _ _).comp (IsLocalRing.residue S),
    ((algebraMap (FractionRing W) C).comp (algebraMap W _)).codRestrict S.toSubring fun w => (hS _).2 (h.1 w), hS,
    fun x hx => ?_, fun _ => rfl⟩
  rw [RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff x).2, map_zero]
  rintro ⟨u, rfl⟩
  have e : ((u : S) : C) * ((u⁻¹ : Sˣ) : S) = 1 := congrArg (fun z : S => (z : C)) u.mul_inv
  have e' := congrArg norm e
  rw [norm_mul, norm_one] at e'
  have := (hS _).1 ((u⁻¹ : Sˣ) : S).2
  nlinarith [norm_nonneg ((u : S) : C), norm_nonneg (((u⁻¹ : Sˣ) : S) : C)]
end GlobalTheory.ThetaClosure
