-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.deg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:01:40.313489+00:00
-- url     : https://prove2.me/submissions/666fcd7d-868b-4de9-b094-b090d467f010

import Definitions.hex_b1.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulG
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (C : ℝ) (P : M.Par) (N : ℕ) :
    (((2 * P.r + 2) * N : ℕ) : ℝ) + C * ((P.r : ℝ) + 1) * CutMP.nDim P.k P.r * ((N : ℝ) + 1) ≤
      (max C 0 + 2) * ((P.r : ℝ) + 1) * CutMP.nDim P.k P.r * ((N : ℝ) + 1) := by
  unfold CutMP.nDim
  have e : (((2 * P.r + 2) * N : ℕ) : ℝ) = (2 * (P.r : ℝ) + 2) * N := by push_cast; ring
  rw [e]
  set n := ((2 * P.r + P.k + 1 : ℕ) : ℝ) with hn_def
  have hn : 1 ≤ n := by
    rw [hn_def]
    exact_mod_cast (by omega : 1 ≤ 2 * P.r + P.k + 1)
  have hr : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hX : 0 ≤ ((P.r : ℝ) + 1) * n * ((N : ℝ) + 1) := by
    have : 0 ≤ n := by linarith
    positivity
  have h1 : C * (((P.r : ℝ) + 1) * n * ((N : ℝ) + 1)) ≤ max C 0 * (((P.r : ℝ) + 1) * n * ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  have h2 : 1 * ((N : ℝ) + 1) ≤ n * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_right hn (by positivity)
  have h3 : ((P.r : ℝ) + 1) * N ≤ ((P.r : ℝ) + 1) * (n * ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [h1, h3]
end Formalism.FourierDecayAlt.P.CutBP
