-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.lower_sum_diagonal_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:26:37.564161+00:00
-- url     : https://prove2.me/submissions/c682b683-9917-4340-a722-14fd6cc4bfc9

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_50.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_ne
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_1a.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_block_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (Y : ℂ) (ρ : M.Ty P) : Pj d ρ * d.weightedSumBis Y * Pj d ρ = 0 := by
  unfold Q.NFData.weightedSumBis
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have : ¬ M.Up P j ρ ρ := fun h => NO.up_ne hj h rfl
  rw [mul_assoc (Pj d ρ), mul_assoc (d.SS j), kap_Pj, mul_smul_comm, mul_smul_comm, ← mul_assoc,
    block_zero hRel this, smul_zero]
end Formalism.FourierDecayAlt.P.NFx4.NO
