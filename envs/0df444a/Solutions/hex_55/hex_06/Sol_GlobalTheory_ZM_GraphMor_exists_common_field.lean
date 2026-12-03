-- Prove2me | solution 1 for GlobalTheory.ZM.GraphMor.exists_common_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:24.13834+00:00
-- url     : https://prove2.me/submissions/04dda52f-d54f-49ea-b8bd-1f324ebd9b3d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_91.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFlatProjectiveThroughPointsGoodFibresStatement
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_59.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionAndGeometricallyConnect
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_02.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyMorphismFromVeryDenseGraphs
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_95.hex_50.Thm_GlobalTheory_VeryDenseFibres_spMap_apply_asIdeal
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.GraphMor
namespace GlobalTheory.ZM.GraphMor
theorem _root_.solution {R K K' : Type} [CommRing R] [Field K] [Field K'] (x : R →+* K) (β : R →+* K')
    (h : RingHom.ker x = RingHom.ker β) :
    ∃ (L : Type) (_ : Field L) (a : K' →+* L) (b : K →+* L), spMap a ≫ spMap β = spMap b ≫ spMap x := by
  let t : Sp K := (default : PrimeSpectrum K)
  let t' : Sp K' := (default : PrimeSpectrum K')
  have e : spMap β t' = spMap x t := PrimeSpectrum.ext (by
    rw [VeryDenseFibres.spMap_apply_asIdeal, VeryDenseFibres.spMap_apply_asIdeal, h])
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := spMap β) (g := spMap x) t' t e
  let L : Type := (pullback (spMap β) (spMap x)).residueField z
  obtain ⟨a, ha⟩ := RepUniq.exists_spMap (R := K') (A := L)
    ((pullback (spMap β) (spMap x)).fromSpecResidueField z ≫ pullback.fst _ _)
  obtain ⟨b, hb⟩ := RepUniq.exists_spMap (R := K) (A := L)
    ((pullback (spMap β) (spMap x)).fromSpecResidueField z ≫ pullback.snd _ _)
  refine ⟨L, inferInstance, a, b, ?_⟩
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]
end GlobalTheory.ZM.GraphMor
