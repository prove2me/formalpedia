-- Prove2me | solution 1 for GlobalTheory.PerpModulus.perp_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:55.718741+00:00
-- url     : https://prove2.me/submissions/45174d73-ea54-4d89-97c8-b5ed58d6772b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_ed.hex_86.Thm_GlobalTheory_PerpModulus_finrank_perp
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_PerpModulus_star_form
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_PerpModulus_mem_ker_pairMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution {V V' : Submodule ℂ (Fin n → ℂ)}
    (h : ∀ y, y ∈ V' ↔ ∀ x ∈ V, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0) (x : Fin n → ℂ)
    (hx : ∀ y ∈ V', star y ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ x) = 0) : x ∈ V := by
  have hK : ∀ y, y ∈ LinearMap.ker (pairMap ε V') ↔
      ∀ z ∈ V', star z ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0 := fun y => mem_ker_pairMap V' y
  have h1 := finrank_perp hK
  have h2 := finrank_perp h
  have hle : V ≤ LinearMap.ker (pairMap ε V') := by
    intro v hv
    rw [mem_ker_pairMap]
    intro y hy
    rw [← star_form, (h y).1 hy v hv, star_zero]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [heq, mem_ker_pairMap]
  exact hx
end GlobalTheory.PerpModulus
