-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN.determinant_norm_one_of_unit_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:11.275674+00:00
-- url     : https://prove2.me/submissions/390387d6-3600-41c5-a55c-d1a4291c988b

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Definitions.hex_2e.hex_16.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThU
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Theorems.hex_e3.hex_8a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_detId_mul_vol_le
import Theorems.hex_45.hex_15.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_cS_cS
import Theorems.hex_be.hex_a6.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_vol_mul_cS_le
import Theorems.hex_a0.hex_6a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_28.hex_3a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_d0.hex_b1.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_cS_mul
import Theorems.hex_ca.hex_ea.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_normOne_ideal_iff_mul_conj
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Matrix
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
theorem _root_.solution (hU : UnitDisc D) : DetIdealsKernelNormOne D := by
  let _ := D.host.cmStar
  intro N L L' _ hL hL'
  have e1 : vol D L * CU.cS D (vol D L) = 1 :=
    le_antisymm (vol_mul_cS_le_one D L (sd_int D hL)) (hU N L hL)
  have e2 : vol D L' * CU.cS D (vol D L') = 1 :=
    le_antisymm (vol_mul_cS_le_one D L' (sd_int D hL')) (hU N L' hL')
  have hA : detId D L L' = vol D L' * CU.cS D (vol D L) := by
    refine le_antisymm ?_ (vol_mul_cS_le D L L' (sd_int D hL))
    calc detId D L L' = detId D L L' * (vol D L * CU.cS D (vol D L)) := by rw [e1, mul_one]
      _ = detId D L L' * vol D L * CU.cS D (vol D L) := by rw [mul_assoc]
      _ ≤ vol D L' * CU.cS D (vol D L) :=
          mul_le_mul' (detId_mul_vol_le D L L') (le_refl _)
  rw [CU.normOne_ideal_iff_mul_conj, hA, CU.cS_mul, cS_cS]
  calc vol D L' * CU.cS D (vol D L) * (CU.cS D (vol D L') * vol D L)
      = (vol D L' * CU.cS D (vol D L')) * (vol D L * CU.cS D (vol D L)) := by ring
    _ = 1 := by rw [e1, e2, mul_one]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
