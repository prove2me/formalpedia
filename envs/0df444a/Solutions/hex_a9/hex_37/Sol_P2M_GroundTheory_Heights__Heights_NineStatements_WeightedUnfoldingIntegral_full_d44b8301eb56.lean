-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_WeightedUnfoldingIntegral_full_d44b8301eb56
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:02.055478+00:00
-- url     : https://prove2.me/submissions/35cc0f22-f62f-4f32-a5d4-9ecd8e17da18

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
import Theorems.hex_3d.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_unfolding_hermitian_lattice_0e247e3ee609
import Theorems.hex_0b.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_matrixHermSpace_surjective_74c17d99f455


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder
universe u
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace WeightedUnfoldingIntegral
theorem _root_.solution : WeightedUnfoldingIntegral.Statement := by
  intro E _ _ _ N V
  have := unfolding_hermitian_lattice (FiniteCovolume.HermitianSpaceComparison.hermitianFormOfMatrix (maximalRealSubfield E) V)
    (Pi.basisFun E (Fin N))
  rwa [FiniteCovolume.HermitianSpaceComparison.matrixHermSpace_surjective] at this
end WeightedUnfoldingIntegral
end GroundTheory.Heights₂.Heights.NineStatements
