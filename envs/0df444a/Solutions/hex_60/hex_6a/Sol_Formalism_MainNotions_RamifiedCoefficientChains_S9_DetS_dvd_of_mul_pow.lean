-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS.dvd_of_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:34.674975+00:00
-- url     : https://prove2.me/submissions/b8380c20-93b5-4f9f-a7bb-7f27fa3b6154

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (x c l : O) (hl : l ≠ 0) (hc : IsUnit c)
    (A B : ℕ) (hAB : A ≤ B) (h : x * l ^ A = c * l ^ B) : x ∣ l ^ (B - A) := by
  have hB : l ^ B = l ^ (B - A) * l ^ A := by rw [← pow_add, Nat.sub_add_cancel hAB]
  rw [hB, ← mul_assoc] at h
  have hx : x = c * l ^ (B - A) := mul_right_cancel₀ (pow_ne_zero A hl) h
  obtain ⟨v, rfl⟩ := hc
  exact ⟨↑v⁻¹, by rw [hx, mul_comm (v : O), mul_assoc, Units.mul_inv, mul_one]⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
