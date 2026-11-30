-- Prove2me | solution 1 for Nikodym.LowerBound.IsHomogeneousElem.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:11:09.683649+00:00
-- url     : https://prove2.me/submissions/34ac7dfc-2fdc-4e4d-9562-344d151d12d8

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
namespace IsHomogeneousElem
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    {r₁ r₂ : MvPolynomial (Fin n) K ⧸ J} {e₁ e₂ : ℕ} (h₁ : IsHomogeneousElem J r₁ e₁)
    (h₂ : IsHomogeneousElem J r₂ e₂) : IsHomogeneousElem J (r₁ * r₂) (e₁ + e₂) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  exact ⟨G₁ * G₂, hG₁.mul hG₂, map_mul _ _ _⟩
end IsHomogeneousElem
end Nikodym.LowerBound
