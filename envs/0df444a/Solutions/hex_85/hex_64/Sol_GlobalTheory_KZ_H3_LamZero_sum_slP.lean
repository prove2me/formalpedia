-- Prove2me | solution 1 for GlobalTheory.KZ.H3.LamZero.sum_slP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:29:03.257984+00:00
-- url     : https://prove2.me/submissions/0636811e-c369-46f2-89fc-657039d7d9d4

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationLinearHeckeStableStatement
import Definitions.hex_37.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationTrivialEqZeroStatement
import Definitions.hex_b3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialEigenvalueCongruenceVanishes
import Theorems.hex_64.hex_cc.Thm_GlobalTheory_KZ_H3_LamZero_map_slP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.LamZero
variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℤ_[l] E]
namespace GlobalTheory.KZ.H3.LamZero
theorem _root_.solution {k : ℕ} (v : Fin k → E) (m : Matrix (Fin 2) (Fin 2) ℤ) (A B : Fin k → MvPolynomial (Fin 2) ℤ_[l]) :
    ∑ a, v a • MvPolynomial.map (algebraMap ℤ_[l] E) (slP m (A a) - B a) =
      slP m (∑ a, v a • MvPolynomial.map (algebraMap ℤ_[l] E) (A a)) -
        ∑ a, v a • MvPolynomial.map (algebraMap ℤ_[l] E) (B a) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, RingHom.map_sub, map_slP, smul_sub]
end GlobalTheory.KZ.H3.LamZero
