-- Prove2me | solution 1 for Nikodym.LowerBound.IsHomogeneousElem.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:45.24288+00:00
-- url     : https://prove2.me/submissions/47137552-95eb-4d40-92f2-6f95ec409867

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
namespace IsHomogeneousElem
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    {r₁ r₂ : MvPolynomial (Fin n) K ⧸ J} {e : ℕ} (h₁ : IsHomogeneousElem J r₁ e)
    (h₂ : IsHomogeneousElem J r₂ e) : IsHomogeneousElem J (r₁ + r₂) e := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  exact ⟨G₁ + G₂, hG₁.add hG₂, map_add _ _ _⟩
end IsHomogeneousElem
end Nikodym.LowerBound
