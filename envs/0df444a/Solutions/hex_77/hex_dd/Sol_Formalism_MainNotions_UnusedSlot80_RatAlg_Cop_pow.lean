-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.RatAlg.Cop.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:07:52.878327+00:00
-- url     : https://prove2.me/submissions/9386e883-1b70-42ff-9e16-7631780cf993

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]
namespace Formalism.MainNotions.UnusedSlot80.RatAlg
namespace Cop
theorem _root_.solution {t a b : R} (h : Cop t a b) (m k : ℕ) : Cop t (a ^ m) (b ^ k) := by
  obtain ⟨κ, x, y, h⟩ := h
  have hmem : t ^ κ ∈ Ideal.span {a} ⊔ Ideal.span {b} :=
    h ▸ Submodule.add_mem_sup (Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self a))
      (Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self b))
  have hpow : (t ^ κ) ^ (m + k) ∈ (Ideal.span {a} ⊔ Ideal.span {b}) ^ (m + k) := Ideal.pow_mem_pow hmem _
  have hle := Ideal.sup_pow_add_le_pow_sup_pow (I := Ideal.span {a}) (J := Ideal.span {b}) (n := m) (m := k)
  have hmem2 := hle hpow
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hmem2
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hmem2
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.1 hv
  exact ⟨κ * (m + k), x', y', by rw [pow_mul, ← huv]⟩
end Cop
end Formalism.MainNotions.UnusedSlot80.RatAlg
