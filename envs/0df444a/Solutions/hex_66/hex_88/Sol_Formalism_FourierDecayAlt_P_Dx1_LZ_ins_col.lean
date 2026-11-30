-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.ins_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:57:54.691332+00:00
-- url     : https://prove2.me/submissions/ba93bf3a-7dee-4f2b-b342-3e7af98558ea

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_11.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_zero_mul
import Theorems.hex_69.hex_f2.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_one_mul
import Theorems.hex_8b.hex_a4.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_mul_zero
import Theorems.hex_c9.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eU_apply
import Theorems.hex_76.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_bd.hex_01.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_insOp_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution {a : S} (M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Op X))) (hM : ∀ i j, Free a (M i j)) {u : Wd.Ix S}
    (hu : u a = 0) : insOp a M u Wd.e1 = M 0 0 u Wd.e1 := by
  rw [insOp_apply, Fintype.sum_eq_single (0 : Fin 2), Fintype.sum_eq_single (0 : Fin 2), Fintype.sum_eq_single u]
  · rw [eU_apply, if_pos ⟨hu, hu, fun _ _ => rfl⟩, cOp_one_mul]
  · intro v hv
    rw [eU_apply, if_neg ?_, cOp_zero_mul]
    rintro ⟨_, h2, h3⟩
    apply hv
    funext c
    by_cases hc : c = a
    · subst hc
      rw [h2, hu]
    · exact (h3 c hc).symm
  · intro j hj
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v a = j
    · have hne : v a ≠ (Wd.e1 : Wd.Ix S) a := by rw [hv, orderedCechToCatCochainsOne_apply_valueAtSubset]; exact hj
      rw [hM 0 j v Wd.e1 hne, cOp_mul_zero]
    · rw [eU_apply, if_neg (fun h => hv h.2.1), cOp_zero_mul]
  · intro i hi
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
    rw [eU_apply, if_neg (fun h => hi (h.1.symm.trans hu)), cOp_zero_mul]
end Formalism.FourierDecayAlt.P.Dx1.LZ
