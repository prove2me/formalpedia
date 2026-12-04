-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLB.opOrder_capOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:59:39.738419+00:00
-- url     : https://prove2.me/submissions/b1f7289b-7a37-4dbe-bf32-c54144ce5eb7

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_9f.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliDetAdInvariant
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Theorems.hex_ea.hex_86.Thm_Formalism_FourierDecayAlt_P_TLB_cTerm_word
import Theorems.hex_bc.hex_da.Thm_Formalism_FourierDecayAlt_P_TLB_cTerm_word_le
import Theorems.hex_4a.hex_23.Thm_Formalism_FourierDecayAlt_P_TLB_opOrder_cons_eq
import Theorems.hex_e7.hex_bf.Thm_Formalism_FourierDecayAlt_P_TLB_zero_lie
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TLB
theorem _root_.solution (s : ℂ) (Lw : List (ℂ × List (B.Mat k r)))
    (hL : ∀ cw ∈ Lw, cw.2.length ≤ 2 * r + k + 1) :
    B.opOrder (capOp k r Wp Wq s Lw) = 2 * r + k + 1 := by
  have hw : (cTerm (Wp := Wp) (Wq := Wq) 0 (List.replicate (2 * r + k + 1) (0 : B.Mat k r))).word =
      List.replicate (2 * r + k + 1) 0 :=
    cTerm_word fun X hX => by rw [List.eq_of_mem_replicate hX]; exact zero_lie
  unfold capOp
  rw [opOrder_cons_eq, hw, List.length_replicate]
  intro T hT
  rw [hw, List.length_replicate]
  obtain ⟨cw, hcw, rfl⟩ := List.mem_map.1 hT
  exact (cTerm_word_le _ _).trans (hL cw hcw)
end Formalism.FourierDecayAlt.P.TLB
