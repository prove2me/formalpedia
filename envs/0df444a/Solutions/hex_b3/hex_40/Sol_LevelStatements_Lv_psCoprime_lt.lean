-- Prove2me | solution 1 for LevelStatements.Lv.psCoprime_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:05:50.915504+00:00
-- url     : https://prove2.me/submissions/9eab6611-9110-4f65-8a2e-d744f46533aa

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Theorems.hex_c4.hex_d4.Thm_P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1
import Theorems.hex_09.hex_f5.Thm_LevelStatements_Lv_psCoprime_qdvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace LevelStatements.Lv
open PowerSeries IsLocalRing
private theorem algHom_iterate_C_add_mul {O : Type} [CommRing O] (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (c : O) (s : ℕ) (b d : PowerSeries O) :
    (⇑φ)^[s] (C c + b * d) = C c + (⇑φ)^[s] b * (⇑φ)^[s] d := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_add, map_mul, powerSeries_algHom_C']
end LevelStatements.Lv
end
end

set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (s s' : ℕ) (hs : s < s') :
    (C (l : O) : PowerSeries O) ∈ Ideal.span {(⇑φ)^[s] (X + C (l : O)), (⇑φ)^[s'] (X + C (l : O))} := by
  obtain ⟨t, rfl⟩ : ∃ t, s' = s + (t + 1) := ⟨s' - s - 1, by omega⟩
  obtain ⟨q, hq⟩ := psCoprime_qdvd l φ h t
  have hq' : (⇑φ)^[t + 1] (X + C (l : O)) = C (l : O) + (X + C (l : O)) * q := by
    linear_combination hq
  have e : (⇑φ)^[s + (t + 1)] (X + C (l : O)) =
      C (l : O) + (⇑φ)^[s] (X + C (l : O)) * (⇑φ)^[s] q := by
    rw [Function.iterate_add_apply, hq', algHom_iterate_C_add_mul]
  rw [Ideal.mem_span_pair]
  exact ⟨-((⇑φ)^[s] q), 1, by linear_combination e⟩
end LevelStatements.Lv
