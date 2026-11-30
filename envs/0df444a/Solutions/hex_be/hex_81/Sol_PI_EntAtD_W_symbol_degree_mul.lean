-- Prove2me | solution 1 for PI.EntAtD.W.symbol_degree_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:31:29.788651+00:00
-- url     : https://prove2.me/submissions/a4aee8fe-d188-4994-96af-42e08d6df626

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_f6.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_SDegMul
import Theorems.hex_49.hex_cd.Thm_PI_EntAtD_W_sdegMul_zero
import Theorems.hex_95.hex_5b.Thm_PI_EntAtD_W_sdegMul_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
variable {A : Type} [CommRing A] {ι : Type} (d : ι → Derivation ℤ A A)
namespace PI.EntAtD.W
theorem _root_.solution : ∀ (n k l : ℕ) (f g : A), k + l = n → SDegD d k f → SDegD d l g → SDegD d n (f * g)
  | 0, k, l, f, g, hn, hf, hg => by
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    intro j
    rw [Derivation.leibniz, hf j, hg j, smul_zero, smul_zero, add_zero]
  | n + 1, k, l, f, g, hn, hf, hg => by
    intro j
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply sdegMul_add
    · cases l with
      | zero => rw [show d j g = 0 from hg j, mul_zero]; exact sdegMul_zero d n
      | succ l => exact solution n k l f (d j g) (by omega) hf (hg j)
    · cases k with
      | zero => rw [show d j f = 0 from hf j, mul_zero]; exact sdegMul_zero d n
      | succ k => exact solution n l k g (d j f) (by omega) hg (hf j)
end PI.EntAtD.W
