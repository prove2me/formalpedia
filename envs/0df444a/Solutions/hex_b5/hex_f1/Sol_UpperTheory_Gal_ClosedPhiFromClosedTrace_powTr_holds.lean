-- Prove2me | solution 1 for UpperTheory.Gal.ClosedPhiFromClosedTrace.powTr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:15.553495+00:00
-- url     : https://prove2.me/submissions/6d2549c1-2cf4-4ec0-8717-e162098020f2

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IsOp2One
import Definitions.hex_bf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapNormEqOfMapPowEq
import Definitions.hex_da.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_PowTrHolds
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_d1.hex_87.Thm_GlobalTheory_AboveL_eig_pow_of_rep
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_67.hex_54.Thm_GlobalTheory_WeilDeligne_WD_charPol_monic
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory.Gal.ClosedPhiFromClosedTrace
namespace UpperTheory.Gal.ClosedPhiFromClosedTrace
theorem _root_.solution :
    PowTr := by
  intro E Ω _ _ _ _ _ w A h x σ n
  have h1 : (x.charPol (σ ^ n)).roots = Multiset.map (fun y => y ^ n) (x.charPol σ).roots :=
    GlobalTheory.AboveL.eig_pow_of_rep x σ n
  show (Multiset.map (fun y => y ^ n) (x.charPol σ).roots).sum = _
  rw [← h1, Polynomial.Splits.nextCoeff_eq_neg_sum_roots_of_monic (IsAlgClosed.splits _)
    (x.charPol_monic _), neg_neg]
end UpperTheory.Gal.ClosedPhiFromClosedTrace
