-- Prove2me | solution 1 for GlobalTheory.Proof.shape_normalisedThetaCombinations_dualBases_at_d.expS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:54:19.264837+00:00
-- url     : https://prove2.me/submissions/b772dd4b-12ff-42b2-a060-104f2d2d31c0

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualLocalBasesEigenframeAtRamifiedPrimeStatement
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfMemSq
import Definitions.hex_b9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicSeriesLinearCoordsEqFlatTaylor
import Definitions.hex_83.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAllPlacesStatement
import Definitions.hex_2e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_59.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ShapeNormalisedThetaCombinationsDualBasesAtD
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.MainNotions.G (HH)
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.shape_normalisedThetaCombinations_dualBases_at_d
namespace GlobalTheory.Proof.shape_normalisedThetaCombinations_dualBases_at_d
theorem _root_.solution (D : D7) {N N' : ℕ} {p : ℕ} [Fact p.Prime] (S : ℂ_[p]) (u : HH D → ℂ_[p]) :
    product_zeroth_first_parts.expS ℂ_[p] (-(S • ∑ t : HH D, u t • ∑ a : Fin N, ∑ b : Fin N',
      (MvPowerSeries.X ((false, t), a, b) * MvPowerSeries.X ((true, t), a, b) :
        MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p]))) =
    Formalism.DworkPowerSeriesWeights.mvExp ((-S) • Formalism.L2.Th1.G.betaPair (HH D) N N' u) := by
  have e : (-(S • ∑ t : HH D, u t • ∑ a : Fin N, ∑ b : Fin N',
      (MvPowerSeries.X ((false, t), a, b) * MvPowerSeries.X ((true, t), a, b) :
        MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p]))) =
      (-S) • Formalism.L2.Th1.G.betaPair (HH D) N N' u := by
    rw [neg_smul]
    congr 2
    unfold Formalism.L2.Th1.G.betaPair
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, MvPowerSeries.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc]
  rw [e]
  rfl
end GlobalTheory.Proof.shape_normalisedThetaCombinations_dualBases_at_d
