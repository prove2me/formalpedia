-- Prove2me | solution 1 for GlobalTheory.AddJet.hur_of_simeq0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:17.877541+00:00
-- url     : https://prove2.me/submissions/d84bf2b8-9692-4730-bd98-325d7005d069

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_b1.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExponentialSpecification
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_2a.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstZeroOfConstantCoeff
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramified
import Theorems.hex_bd.hex_1c.Thm_GlobalTheory_AddJet_cc_expF
import Theorems.hex_92.hex_bd.Thm_GlobalTheory_AddJet_hurwitz_integral_expSeries_single_variable
import Theorems.hex_c1.hex_a9.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_constantCoeff_mvExp
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_86.hex_02.Thm_Formalism_L2_KerInert_Jet_hur_inv
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_bc.hex_ed.Thm_Formalism_L2_KerInert_Jet_hur_of_pderiv
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_c7.hex_d9.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_constantCoeff_mvExp
import Theorems.hex_4e.hex_a2.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_pderiv_mvExp
import Theorems.hex_26.hex_dc.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_substMv_mvExp
import Theorems.hex_d6.hex_dc.Thm_Formalism_L2_Th1_C_constantCoeff_mvExp
import Theorems.hex_eb.hex_1f.Thm_Formalism_L2_Th1_C_pderiv_mvExp
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.AddJet
open MvPowerSeries Formalism.L2.KerInert.Jet
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2)
open Formalism.L2.Th1.D (expF IsMul)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
namespace GlobalTheory.AddJet
theorem _root_.solution {τ : Type} [Fintype τ] [DecidableEq τ] (l : ℕ) (hl : 2 ≤ l)
    {h : MvPowerSeries τ K} (hs : Simeq h 0) :
    Hur (ball K) (subst (fun i => (at1 i (expF K l) : MvPowerSeries τ K)) h) := by
  obtain ⟨h0, hI⟩ := hs
  rw [sub_zero] at h0 hI
  have hφ0 : ∀ i : τ, constantCoeff (at1 i (expF K l) : MvPowerSeries τ K) = 0 :=
    fun i => Formalism.L2.Th1.D.Pair.constantCoeff_inVar_eq_zero i (cc_expF l hl)
  have hE : Hur (ball K) (Formalism.L2.Th1.C.mvExp h) := hur_of_int _ fun n => hI n
  have hS := hur_subst (ball K) hφ0 (fun i => hurwitz_integral_expSeries_single_variable l hl i) hE
  rw [Formalism.L2.Th1.C.IntegralMvPolynomialLemmas.substMv_mvExp h0 hφ0] at hS
  set g := subst (fun i => (at1 i (expF K l) : MvPowerSeries τ K)) h with hg
  have hg0 : constantCoeff g = 0 := by rw [hg, cc_subst hφ0, h0]
  have h1 : constantCoeff (Formalism.L2.Th1.C.mvExp g) = 1 := Formalism.L2.Th1.C.constantCoeff_mvExp hg0
  have hEi : Hur (ball K) (Formalism.L2.Th1.C.mvExp g)⁻¹ := hur_inv _ hS h1
  refine hur_of_pderiv _ (by rw [hg0]; exact (ball K).zero_mem) fun i => ?_
  have e : pderiv K i g = pderiv K i (Formalism.L2.Th1.C.mvExp g) * (Formalism.L2.Th1.C.mvExp g)⁻¹ := by
    rw [Formalism.L2.Th1.C.pderiv_mvExp hg0, mul_assoc,
      MvPowerSeries.mul_inv_cancel _ (by rw [h1]; exact one_ne_zero), mul_one]
  rw [e]
  exact hur_mul _ (hur_pderiv _ hS i) hEi
end GlobalTheory.AddJet
