-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.reduction_comm_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:26:51.661982+00:00
-- url     : https://prove2.me/submissions/5df0a813-ed07-4128-9bad-f8a79594c2e3

import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
theorem _root_.solution (P : MvPolynomial (Fin n × Fin n) R) :
    redG φ n (io R n P) = io S n (MvPolynomial.map φ P)  := by
  first | (unfold Formalism.MainNotions.G.Joints.KP.redG Formalism.MainNotions.G.Joints.KP.io; simp) | simp [Formalism.MainNotions.G.Joints.KP.redG, Formalism.MainNotions.G.Joints.KP.io]

