-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO.HfInt_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:16.694699+00:00
-- url     : https://prove2.me/submissions/a0d9146e-c292-4875-becb-7e424ddf5f01

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Definitions.hex_51.hex_fc.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndepOfGen
import Theorems.hex_31.hex_8d.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_good_zero
import Theorems.hex_21.hex_a2.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_good_add
import Theorems.hex_12.hex_f7.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_good_neg
import Theorems.hex_9c.hex_75.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_zero_left
import Theorems.hex_d9.hex_17.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_zero_right
import Theorems.hex_16.hex_1c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_neg_left
import Theorems.hex_9a.hex_22.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_neg_right
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_79.hex_21.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_d2.hex_99.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable {D : Car} {N N' : ℕ}
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) (S : Set (VC D N N'))
    (h : ∀ x ∈ S, ∀ y ∈ S, Good D (Hf D T x y)) : HfInt T (AddSubgroup.closure S) := by
  have h1 : ∀ x ∈ AddSubgroup.closure S, ∀ y ∈ S, Good D (Hf D T x y) := by
    intro x hx y hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx y hy
    | zero => rw [Hf_zero_left]; exact good_zero
    | add x x' _ _ h1 h2 => rw [Hf_add_left]; exact good_add h1 h2
    | neg x _ h1 => rw [Hf_neg_left]; exact good_neg h1
  intro x hx y hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => exact h1 x hx y hy
  | zero => rw [Hf_zero_right]; exact good_zero
  | add y y' _ _ h1 h2 => rw [Hf_add_right]; exact good_add h1 h2
  | neg y _ h1 => rw [Hf_neg_right]; exact good_neg h1
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
