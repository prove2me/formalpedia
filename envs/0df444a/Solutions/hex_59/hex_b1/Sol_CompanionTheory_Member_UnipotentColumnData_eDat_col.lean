-- Prove2me | solution 1 for CompanionTheory.Member.UnipotentColumnData.eDat_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:01:16.407249+00:00
-- url     : https://prove2.me/submissions/16ad621a-0f3f-41b8-9514-a0b2534a52ef

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
import Theorems.hex_d7.hex_52.Thm_CompanionTheory_Member_UnipotentColumnData_eDat_idem
import Theorems.hex_6e.hex_a9.Thm_CompanionTheory_Member_UnipotentColumnData_card_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]
namespace CompanionTheory.Member.UnipotentColumnData
theorem _root_.solution {N : ℕ} (s k : ℕ) (hc : s + k < N) (P : Mt g N → Prop) (φ : Mt g N → ZMod g)
    (ψ : AddChar (ZMod g) ℂ)
    (hP : ∀ M, P M ↔ IsUniUp M ∧ ∀ a, s ≤ a → a < s + k → entN M a (s + k) = 0)
    (h1 : P 1) (hmul : ∀ M M', P M → P M' → P (M * M'))
    (hφ : ∀ M M', P M → P M' → φ (M * M') = φ M + φ M') :
    eDat g N P φ ψ * eDat g N P φ ψ = eDat g N P φ ψ ∧
      (eDat g N P φ ψ).coeff 1 = (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹ := by
  obtain ⟨e1, e2⟩ := eDat_idem P φ ψ h1 hmul hφ
  exact ⟨e1, e2.trans (card_col s k hc P hP)⟩
end CompanionTheory.Member.UnipotentColumnData
