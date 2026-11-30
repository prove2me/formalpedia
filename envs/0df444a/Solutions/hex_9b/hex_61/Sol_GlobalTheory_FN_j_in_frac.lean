-- Prove2me | solution 1 for GlobalTheory.FN.j_in_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:24.704179+00:00
-- url     : https://prove2.me/submissions/63585eca-9ac6-4fa9-89d0-0a8137c9771f

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCuspExpansionJInvariantStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityPropertiesStatement
import Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
import Definitions.hex_cf.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJInvariantInModularFunctionFractionField
import Theorems.hex_34.hex_4f.Thm_GlobalTheory_FN_mem_ring_of_inR
import Theorems.hex_17.hex_fa.Thm_GlobalTheory_T_cmp_mul_ofSL_and_up_cmp_eq_up_mob
import Theorems.hex_cb.hex_2a.Thm_GlobalTheory_T_exists_integral_cuspExpansion_jInvariant
import Theorems.hex_f2.hex_4e.Thm_GlobalTheory_T_isCuspExpansionAtInfinity_properties
import Theorems.hex_5c.hex_58.Thm_GlobalTheory_T_lv_jT_one_and_jT_smul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN
namespace GlobalTheory.FN
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε), ∃ a : GlobalTheory.FN.ring ε.range, (a : ℍ → ℂ) = jT ∧ (∀ γ : SL(2, ℤ), T.sl (ofSL γ) (T.io a) = T.io a) ∧ (T.exp (T.io a)).coeff (-1) = 1 ∧ (∀ r : ℚ, r < -1 → (T.exp (T.io a)).coeff r = 0) ∧ ∀ r : ℚ, ∃ n : ℤ, (T.exp (T.io a)).coeff r = n := by
  intro Ω _ _ _ ε T
  have hlv := (GlobalTheory.T.lv_jT_one_and_jT_smul_eq ε.range).1
  let a : GlobalTheory.FN.ring ε.range := ⟨jT, mem_ring_of_inR ⟨1, 1, one_pos, hlv⟩⟩
  have ha : (a : ℍ → ℂ) = jT := rfl
  obtain ⟨h, hexp, h1, h2, h3⟩ := GlobalTheory.T.exists_integral_cuspExpansion_jInvariant Ω ε
  have heq : T.exp (T.io a) = h :=
    (GlobalTheory.T.isCuspExpansionAtInfinity_properties Ω ε).2.1 jT _ _ (T.exp_io a) hexp
  refine ⟨a, ha, fun γ => ?_, ?_, ?_, ?_⟩
  · apply T.sl_io
    rw [ha, (GlobalTheory.T.cmp_mul_ofSL_and_up_cmp_eq_up_mob).2.2.1 γ jT]
    funext τ
    exact ((GlobalTheory.T.lv_jT_one_and_jT_smul_eq ε.range).2 γ τ).symm
  · rw [heq]; exact h1
  · rw [heq]; exact h2
  · rw [heq]; exact h3
end GlobalTheory.FN
