-- Prove2me | solution 1 for GlobalTheory.KZ.H3.exists_kum_of_mem_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:44:55.164112+00:00
-- url     : https://prove2.me/submissions/8f74bfe9-89b4-40cf-8888-0e9db7dd9c22

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongrStatement
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterOfUpperHalfPlaneRootStatement
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmulStatement
import Definitions.hex_15.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsRootOfMemUnStatement
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterAtLevelOfMemKummerModule
import Theorems.hex_65.hex_65.Thm_GlobalTheory_T_exists_isRoot_of_mem_Un_of_jHol
import Theorems.hex_42.hex_59.Thm_GlobalTheory_T_exists_kummerCharacter_of_upperHalfPlane_root
import Theorems.hex_28.hex_55.Thm_GlobalTheory_T_isKummerCharacterAtLevel_add_zero_congr
import Theorems.hex_3e.hex_f6.Thm_GlobalTheory_T_isKummerCharacterAtLevel_padicInt_smul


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
namespace GlobalTheory.KZ.H3
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ)
    [Fact l.Prime], JHol X → ∀ (n : ℕ), ∀ x ∈ X.A l, ∃ χ : SL(2, ℤ) → ZMod (l ^ n), Kum X l n x χ := by
  intro Ω _ _ ε X l _ hJ n x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, he⟩ := hy n
    have hm : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
    obtain ⟨a, b, hab⟩ := GlobalTheory.T.exists_isRoot_of_mem_Un_of_jHol Ω ε X hJ (l ^ n) hm f hf
    exact GlobalTheory.T.exists_kummerCharacter_of_upperHalfPlane_root Ω ε X l n y f a b he hab
  | zero => exact ⟨0, (GlobalTheory.T.isKummerCharacterAtLevel_add_zero_congr Ω ε X l n).2.1⟩
  | add y z _ _ hy hz =>
    obtain ⟨χ, hχ⟩ := hy
    obtain ⟨χ', hχ'⟩ := hz
    exact ⟨χ + χ', (GlobalTheory.T.isKummerCharacterAtLevel_add_zero_congr Ω ε X l n).1 y z χ χ' hχ hχ'⟩
  | smul c y _ hy =>
    obtain ⟨χ, hχ⟩ := hy
    exact ⟨_, GlobalTheory.T.isKummerCharacterAtLevel_padicInt_smul Ω ε X l n c y χ hχ⟩
end GlobalTheory.KZ.H3
