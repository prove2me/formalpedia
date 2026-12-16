-- Prove2me | solution 1 for GlobalTheory.JetChain.constantCoeff_subst_linS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:04.635223+00:00
-- url     : https://prove2.me/submissions/acccd391-da09-4215-a7d3-dd7d8d4dde48

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_98.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapFrameEqApplyQAdaptedCoordinates
import Theorems.hex_7f.hex_0c.Thm_GlobalTheory_JetChain_constantCoeff_linS
import Theorems.hex_ba.hex_bf.Thm_GlobalTheory_JetChain_hasSubst_linS
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.JetChain
variable {σ κ K : Type} [CommRing K] [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
namespace GlobalTheory.JetChain
theorem _root_.solution (c : σ → κ → K) (F : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst (linS c) F) = MvPowerSeries.constantCoeff F := by
  have hs := hasSubst_linS c
  have e : F = algebraMap K (MvPowerSeries σ K) (MvPowerSeries.constantCoeff F) +
      (F - algebraMap K (MvPowerSeries σ K) (MvPowerSeries.constantCoeff F)) := by ring
  have h0 : MvPowerSeries.constantCoeff (F - algebraMap K (MvPowerSeries σ K) (MvPowerSeries.constantCoeff F)) = 0 := by
    rw [← MvPowerSeries.c_eq_algebraMap, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have h1 := MvPowerSeries.constantCoeff_subst_eq_zero hs (constantCoeff_linS c) h0
  rw [← MvPowerSeries.coe_substAlgHom hs] at h1 ⊢
  conv_lhs => rw [e, map_add, AlgHom.commutes]
  rw [map_add, h1, add_zero, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
end GlobalTheory.JetChain
