-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.redKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:33.905154+00:00
-- url     : https://prove2.me/submissions/c8bcd7dc-9da6-453b-be37-b207698f417d

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_95.hex_12.Thm_Formalism_MainNotions_G_Joints_KP_reduction_comm_inclusion
import Theorems.hex_ef.hex_54.Thm_Formalism_MainNotions_G_Joints_KP_coordinate_inclusion_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution : RedKer := by
  intro O _ _ _ w hw n x hx
  obtain ⟨⟨P, t⟩, h⟩ := IsLocalization.surj (Submonoid.powers (genMat O n).det) x
  have h' : x * io O n (t : MvPolynomial (Fin n × Fin n) O) = io O n P := h
  have h1 : io (IsLocalRing.ResidueField O) n (MvPolynomial.map (IsLocalRing.residue O) P) = 0 := by
    rw [← reduction_comm_inclusion, ← h', map_mul, hx, zero_mul]
  have h2 : MvPolynomial.map (IsLocalRing.residue O) P = 0 :=
    coordinate_inclusion_injective (IsLocalRing.ResidueField O) n (h1.trans (map_zero _).symm)
  have h3 : (C w : MvPolynomial (Fin n × Fin n) O) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    have h4 : IsLocalRing.residue O (coeff m P) = 0 := by
      rw [← coeff_map, h2, coeff_zero]
    rw [IsLocalRing.residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer w).1 hw,
      Ideal.mem_span_singleton] at h4
    exact h4
  obtain ⟨Q, rfl⟩ := h3
  have hu : IsUnit (io O n (t : MvPolynomial (Fin n × Fin n) O)) := IsLocalization.map_units _ t
  obtain ⟨v, hv⟩ := hu
  refine ⟨io O n Q * ((v⁻¹ : (GLCoord O n)ˣ) : GLCoord O n), ?_⟩
  have h5 : io O n (C w) = algebraMap O (GLCoord O n) w :=
    (IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n × Fin n) O) (GLCoord O n) w).symm
  rw [← hv, map_mul, h5] at h'
  calc x = x * (v : GLCoord O n) * ((v⁻¹ : (GLCoord O n)ˣ) : GLCoord O n) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = algebraMap O (GLCoord O n) w * (io O n Q * ((v⁻¹ : (GLCoord O n)ˣ) : GLCoord O n)) := by
        rw [h', mul_assoc]
end Formalism.MainNotions.G.Joints.KP
