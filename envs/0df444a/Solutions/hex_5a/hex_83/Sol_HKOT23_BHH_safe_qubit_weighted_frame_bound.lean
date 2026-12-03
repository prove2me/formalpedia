-- Prove2me | solution 1 for HKOT23.BHH.safe_qubit_weighted_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:28.993716+00:00
-- url     : https://prove2.me/submissions/22bad723-0e0c-4b1a-b915-54efcf9c1850

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_be.hex_0c.Thm_HKOT23_BHH_permutation_weighted_frame_bound
import Theorems.hex_ef.hex_d8.Thm_HKOT23_BHH_safeMixingWindow_frame_factor
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n)
    {K : Type*} [Fintype K] [DecidableEq K]
    (Y : Equiv.Perm (Fin r) → Matrix K K ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hY : ∀ π,‖Y π‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix (HKOT23.BHH.permutationChainFrameMatrix 2 r n) Y‖ ≤ 2*C := by
  have hfactor := HKOT23.BHH.safeMixingWindow_frame_factor hr n hn
  have hd : (r:ℝ)^2/(2:ℝ)^n ≤ 1 := by linarith
  have hmoment : (r:ℝ)^2 ≤ (2:ℝ)^n := (div_le_one (by positivity)).mp hd
  exact (HKOT23.BHH.permutation_weighted_frame_bound (d := 2) (by decide) r n
    (by simpa only [Nat.cast_ofNat] using hmoment) Y C hC hY).trans
      (by simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_right hfactor hC)
