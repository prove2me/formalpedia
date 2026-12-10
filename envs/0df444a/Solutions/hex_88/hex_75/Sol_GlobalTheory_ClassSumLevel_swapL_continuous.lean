-- Prove2me | solution 1 for GlobalTheory.ClassSumLevel.swapL_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:48:20.465603+00:00
-- url     : https://prove2.me/submissions/e7082e3b-72d9-49d2-bfaa-538820ce205b

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFundamentalDomainEqSumDoubleCosetAvg
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralDefiniteQuotientEqClassSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassSumLevel
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (topTens)
variable (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.ClassSumLevel
theorem _root_.solution : letI := tensTopL (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
    Continuous (swapL F E) ∧ Continuous (swapL F E).symm := by
  letI : Algebra (FiniteAdeleRing (𝓞 F) F) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) := Algebra.TensorProduct.rightAlgebra
  letI := tensTopL (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
  haveI : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  haveI : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F ⊗[F] E) := ⟨rfl⟩
  haveI := IsModuleTopology.toContinuousAdd (FiniteAdeleRing (𝓞 F) F) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)
  haveI := IsModuleTopology.toContinuousSMul (FiniteAdeleRing (𝓞 F) F) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)
  haveI := IsModuleTopology.toContinuousAdd (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F ⊗[F] E)
  haveI := IsModuleTopology.toContinuousSMul (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F ⊗[F] E)
  exact ⟨IsModuleTopology.continuous_of_linearMap (swapL F E).toLinearMap,
    IsModuleTopology.continuous_of_linearMap (swapL F E).symm.toLinearMap⟩
end GlobalTheory.ClassSumLevel
