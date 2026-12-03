-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.HerA.reflection_entries_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:42.160692+00:00
-- url     : https://prove2.me/submissions/0b126b27-bf3e-4de3-b673-1a9bd5a91e5b

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_55.hex_62.Thm_Formalism_FourierDecayAlt_P5_HerA_entries_mem_one
import Theorems.hex_dd.hex_0d.Thm_Formalism_FourierDecayAlt_P5_HerA_eval_two_smul
import Theorems.hex_91.hex_6e.Thm_Formalism_FourierDecayAlt_P5_HerA_eval_two_sub
import Theorems.hex_bf.hex_ad.Thm_Formalism_FourierDecayAlt_P5_HerA_permutation_entries_mem
import Theorems.hex_20.hex_70.Thm_Formalism_FourierDecayAlt_P_W_entries_mem_one
import Theorems.hex_f7.hex_7a.Thm_Formalism_FourierDecayAlt_P_Wd4_eval_two_smul
import Theorems.hex_ff.hex_37.Thm_Formalism_FourierDecayAlt_P_Wd4_eval_two_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (a : S) (D : ℂ) : E2 𝒜 (Rh0 (K := ℂ) a D : M2 (SlopeTestRemainingChoices S A)) := by
  unfold Rh0
  exact eval_two_smul _ (eval_two_sub (eval_two_smul _ entries_mem_one) (permutation_entries_mem a))
end Formalism.FourierDecayAlt.P5.HerA
