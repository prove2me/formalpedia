-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.GP.plat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:48:37.216172+00:00
-- url     : https://prove2.me/submissions/ae93f44c-7e4f-4656-84fd-f9cb6e04b64a

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_f6.hex_15.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsometryLinkageTrivialLevel
import Definitions.hex_9c.hex_e8.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsometryLinkageAtSplitPrime
import Theorems.hex_35.hex_0a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_GP_memO_iff
import Theorems.hex_66.hex_d8.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_GP_int_mul_mem
import Theorems.hex_d1.hex_f5.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_GP_hK_nat
import Theorems.hex_89.hex_4a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_GP_crit
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_af.hex_28.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_intK
import Theorems.hex_a8.hex_43.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_G0_herm
import Theorems.hex_79.hex_23.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_exists_nat_mul
import Theorems.hex_48.hex_64.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_int_mem_inverse_half_different
import Theorems.hex_f8.hex_a5.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_trace_conj_integral
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_bd.hex_03.Thm_Formalism_L2_Th1_E_Tor_int_mul_mem
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.GP
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.GP
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ D.host.d) : FS.PLat (G0.cK D) (G0.hK D) (OO D) (LL D) p where
  herm := G0.herm D
  prime := hp
  cO t ht := (memO_iff D _).2 (((memO_iff D t).1 ht).map (G0.cK D).toIntAlgHom)
  smul o ho x hx := by
    obtain ⟨o', rfl⟩ := ho
    rw [Algebra.smul_def]
    exact int_mul_mem D (FL.intK D o') hx
  int x hx y hy := (memO_iff D _).2 (TI.trace_conj_integral D x y hx hy)
  unim x h :=
    (D.host.der.unimodular D.host.𝔟 D.host.𝔟_spec.1 x).2 (fun y hy => h y hy)
  full x := by
    obtain ⟨m, hm, h⟩ := SO.exists_nat_mul D.host.E {x}
    refine ⟨m, hm, ?_⟩
    rw [Algebra.smul_def, map_natCast]
    exact SO.int_mem_inverse_half_different (h x (Finset.mem_singleton_self x))
  nat := hK_nat D
  crit := ⟨_, ⟨AR.om D, rfl⟩, fun t ht h1 h2 => crit D p hp hpd t ht h1 h2⟩
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.GP
