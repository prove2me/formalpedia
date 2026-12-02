-- Prove2me | solution 1 for GlobalTheory.Ker.Inhab.isSelfDualC_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:19:09.234038+00:00
-- url     : https://prove2.me/submissions/521dec7d-77a5-4e69-a61d-0d75fcb8d33d

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticBasisOfSelfD
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Theorems.hex_e1.hex_39.Thm_GlobalTheory_Ker_Inhab_selfDual_diag
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable {D : D7}
namespace GlobalTheory.Ker.Inhab
theorem _root_.solution (D : D7) (N : ℕ) (neg : Fin N → Bool) (p q : ℕ) :
    IsSelfDualC (D := D) (Examples₂.stdSpace Examples₂.star_isIntegral N neg p q) (Examples₂.stdLat N) :=
  ⟨Examples₂.stdLat_isLattice N, selfDual_diag neg _ (Examples₂.stdSpace_gram_apply _ N neg p q)⟩
end GlobalTheory.Ker.Inhab
