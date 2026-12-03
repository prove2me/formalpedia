-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:16.061459+00:00
-- url     : https://prove2.me/submissions/12d539fb-56a5-49ed-b53b-8ddd1e02b1c6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_78.hex_23.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap1
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) (π : M.Ty P) {i i' : ℕ} (hi : i ∈ Icc 1 (P.k - 1)) (hi' : i' ∈ Icc 1 (P.k - 1)) (h : i < i') :
    M.rho P π i' + 1 ≤ M.rho P π i := by
  obtain ⟨n, rfl⟩ : ∃ n, i' = i + 1 + n := ⟨i' - i - 1, by omega⟩
  induction n with
  | zero => exact gap1 hP π hi hi'
  | succ n ih =>
    rw [Finset.mem_Icc] at hi hi'
    have h1 := ih (by rw [Finset.mem_Icc]; omega) (by omega)
    have h2 := gap1 hP π (i := i + 1 + n) (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)
    rw [show i + 1 + (n + 1) = i + 1 + n + 1 by ring]; linarith
end Formalism.FourierDecayAlt.P.NFx4.SX
