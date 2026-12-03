-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.lead_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:21:56.076229+00:00
-- url     : https://prove2.me/submissions/9cdc715d-239a-4d22-b317-82212fa39829

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_mon_eval
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_b9.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx5_mon_eval
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
variable {R : Type*} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (n : ℕ) (c : R) (f : ℂ → R) : Lead n c f ↔
    ∃ p : R[X], p.natDegree ≤ n ∧ p.coeff n = c ∧ ∀ Y, f Y = p.eval (algebraMap ℂ R Y) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨monomial n c + ∑ i ∈ range n, monomial i (a i), ?_, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le (natDegree_monomial_le _)
        (natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (natDegree_monomial_le _).trans (mem_range.1 hi).le)
    · rw [coeff_add, coeff_monomial, if_pos rfl, finsetSum_coeff, sum_eq_zero, add_zero]
      intro i hi
      rw [coeff_monomial, if_neg (mem_range.1 hi).ne]
    · intro Y
      rw [ha, eval_add, eval_monomial, eval_finsetSum, mon_eval]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mon_eval]
  · rintro ⟨p, hp, rfl, hf⟩
    refine ⟨p.coeff, fun Y => ?_⟩
    rw [hf, eval_eq_sum_range' (Nat.lt_succ_of_le hp), sum_range_succ, add_comm, mon_eval]
    congr 1
    exact sum_congr rfl fun i _ => mon_eval _ _ _
end Formalism.FourierDecayAlt.P.MAx1.D5
