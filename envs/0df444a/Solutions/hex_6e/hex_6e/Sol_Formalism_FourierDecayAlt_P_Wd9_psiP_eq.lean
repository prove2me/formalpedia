-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd9.psiP_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:02:12.072053+00:00
-- url     : https://prove2.me/submissions/c26236fe-f303-47fb-93bf-d462f8123e81

import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_96.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondEmbedMulFirstEmbedApply
import Definitions.hex_18.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteOfEntries
import Theorems.hex_a4.hex_01.Thm_Formalism_FourierDecayAlt_P_Wd9_ins_smul
import Theorems.hex_7d.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd9_ins_neg
import Theorems.hex_8e.hex_9c.Thm_Formalism_FourierDecayAlt_P_Wd9_freeOf_J_matrix
import Theorems.hex_17.hex_52.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_mul
import Theorems.hex_ad.hex_d4.Thm_Formalism_FourierDecayAlt_P_Wd3_ins_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd9
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
local notation "JJ" => (Formalism.YangianSpanCharacter.T.J (SlopeTestRemainingChoices S A))
namespace Formalism.FourierDecayAlt.P.Wd9
theorem _root_.solution (TT : K → M2 (SlopeTestRemainingChoices S A)) (q : K → K) (a : S) (Y : K) :
    PsiP TT q a Y = -((q Y)⁻¹ • (ins a JJ * ins a (TT (Y + 1))ᵀ)) := by
  rw [PsiP, ins_neg, ins_smul, Wd1.ins_mul a _ _ (freeOf_J_matrix a)]
end Formalism.FourierDecayAlt.P.Wd9
