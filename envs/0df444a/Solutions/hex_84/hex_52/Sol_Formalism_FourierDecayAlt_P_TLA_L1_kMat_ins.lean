-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.kMat_ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:42.683373+00:00
-- url     : https://prove2.me/submissions/72f5ade4-a72e-48e5-9f59-13314ccf1a33

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_f0.hex_85.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_mul
import Theorems.hex_f3.hex_64.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_eU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {st : Start A} (a : S) {M : M2 (SlopeTestRemainingChoices S A)} (hM : ∀ i j, kMat st (M i j)) : kMat st (ins a M) := by
  intro x y
  unfold ins
  rw [Matrix.sum_apply]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Matrix.sum_apply]
  exact Subalgebra.sum_mem _ fun j _ => kMat_mul (kMat_eU a i j) (hM i j) x y
end Formalism.FourierDecayAlt.P.TLA.L1
