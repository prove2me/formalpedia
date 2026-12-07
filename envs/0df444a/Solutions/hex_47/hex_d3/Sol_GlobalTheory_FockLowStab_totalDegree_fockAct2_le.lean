-- Prove2me | solution 1 for GlobalTheory.FockLowStab.totalDegree_fockAct2_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:47:17.834489+00:00
-- url     : https://prove2.me/submissions/08e03ab1-7155-46a9-85f8-138538a89042

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationACompactIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_84.Thm_GlobalTheory_FockDeg_fockAct2_eq
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerRightFactor_eq_zero_of_isKC
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_FockDeg_omAct_mem_homog
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_JointHarm_fockAct2_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.FockBridge
open scoped Classical
open GlobalTheory GlobalTheory.FockLowStab
open GlobalTheory.RealLift Formalism.BasicNotions.TH
namespace GlobalTheory.FockLowStab
theorem _root_.solution {p q r s : ℕ} {Y : Mat r s} (hY : IsKC Y) (g : Formalism.BasicNotions.TH.Pol p q r s) :
    (fockAct2 p q r s Y g).totalDegree ≤ g.totalDegree := by
  let N := MvPolynomial.restrictTotalDegree (Ix p q × Ix r s) ℂ g.totalDegree
  have hN : fockAct2 p q r s Y g ∈ N := by
    have e : fockAct2 p q r s Y g = ∑ i ∈ Finset.range (g.totalDegree + 1),
        fockAct2 p q r s Y (MvPolynomial.homogeneousComponent i g) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
    rw [e]
    refine N.sum_mem fun i hi => ?_
    have hm : fockAct2 p q r s Y (MvPolynomial.homogeneousComponent i g) ∈ homog (Ix p q × Ix r s) i := by
      rw [GlobalTheory.FockDeg.fockAct2_eq]
      exact GlobalTheory.FockDeg.omAct_mem_homog (fun l l' h => GlobalTheory.FockDeg.lineMatrixKroneckerRightFactor_eq_zero_of_isKC hY l l' h)
        (MvPolynomial.homogeneousComponent_mem i g)
    rw [MvPolynomial.mem_restrictTotalDegree]
    have := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hm).totalDegree_le
    have hi' := Finset.mem_range.1 hi
    omega
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hN
end GlobalTheory.FockLowStab
