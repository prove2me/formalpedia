-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.theta_unitary_linkage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:38:12.108502+00:00
-- url     : https://prove2.me/submissions/ab16cf54-6342-4538-8967-5d41d14620b0

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_2e.hex_16.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThU
import Theorems.hex_04.hex_68.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_normSq_U_of_fd
import Theorems.hex_54.hex_cf.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_normSq_U_of_full
import Theorems.hex_32.hex_e7.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_fullLat
import Theorems.hex_64.hex_91.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_La_zero
import Theorems.hex_71.hex_98.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_fd_bot
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity
theorem _root_.solution : LinkThU := by
  intro D cc hcc δ hδ N N' L L' hA G hG x
  by_cases h0 : δ = 0
  · subst h0
    have hb := FL.La_zero D L L' cc
    haveI : Countable (La D (tor0 D cc 0) L L') := by
      rw [hb]
      exact ⟨⟨fun _ => 0, fun a b _ => Subtype.ext ((AddSubgroup.mem_bot.mp a.2).trans
        (AddSubgroup.mem_bot.mp b.2).symm)⟩⟩
    refine normSq_U_of_fd _ _ ?_ G hG x
    rw [hb]
    exact ⟨Set.univ, FL.fd_bot _⟩
  · exact normSq_U_of_full _ _ (FL.fullLat D L L' hA cc hcc δ h0) G hG x
end Formalism.L2.Ker.Cd.IntegralLatticeDensity
