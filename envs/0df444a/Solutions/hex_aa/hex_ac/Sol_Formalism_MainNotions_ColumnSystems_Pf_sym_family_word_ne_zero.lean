-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sym_family_word_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:09:31.29018+00:00
-- url     : https://prove2.me/submissions/e678c85f-4bb4-4a6a-94ef-90c03f6489ae

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Theorems.hex_b7.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_word_head_formula
import Theorems.hex_73.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_word_eq_head_mul_monomial
import Theorems.hex_12.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_embedding_injective
import Theorems.hex_80.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_ne_zero
import Theorems.hex_c3.hex_6a.Thm_Formalism_MainNotions_ColumnSystems_Pf_top_letter_ne_zero
import Theorems.hex_77.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_top_letter_power_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hp : 0 < X.p) (L : LvDat C0 CE1 CE2 mu X β)
    (G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)) (hG0 : ∀ j, G j ≠ 0)
    (Std : MonH X) (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j) :
    symFam (KK O) X.p C0 CE1 CE2 X β (fun j => L.word O j (G j)) ≠ 0 := by
  rw [sym_family_word_eq_head_mul_monomial L G Std hStd]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) ?_
  · rw [word_head_formula]
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _
      (top_letter_power_ne_zero _ _ (pow_pos hp _).ne')) (pow_ne_zero _ (top_letter_ne_zero _))) (ioD_ne_zero hp β j ?_)
    intro h
    exact hG0 j (rename_injective _ (chain_embedding_injective _ _ _) (by rw [h, map_zero]))
  · intro h
    exact one_ne_zero (monomial_eq_zero.1 h)
end Formalism.MainNotions.ColumnSystems.Pf
