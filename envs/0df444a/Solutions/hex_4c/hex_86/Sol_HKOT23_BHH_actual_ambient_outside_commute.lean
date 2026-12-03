-- Prove2me | solution 1 for HKOT23.BHH.actual_ambient_outside_commute
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:27.074021+00:00
-- url     : https://prove2.me/submissions/20219b26-a4d6-471c-992e-01aed4f77293

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ea.hex_30.Thm_HKOT23_BHH_ambientWindowGround_outside_commute
import Theorems.hex_e9.hex_a7.Thm_HKOT23_BHH_placedHaarMoment_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (k ell : ℕ)
    (hell : 0 < ell) (i j : Fin (b-1))
    (hji : j ∉ HKOT23.BHH.backwardWindow (b-1) (2*ell) i) :
    HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) j*
        HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i=
      HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i*
        HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) j := by
  exact HKOT23.BHH.ambientWindowGround_outside_commute _
    (fun edge => HKOT23.BHH.placedHaarMoment_selfAdjoint hb edge k) ell hell
    (fun i j hij => HKOT23.BHH.placedHaarMoment_commute hb i j k hij) i j hji
