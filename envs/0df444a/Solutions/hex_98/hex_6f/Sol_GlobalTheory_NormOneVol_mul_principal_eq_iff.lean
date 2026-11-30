-- Prove2me | solution 1 for GlobalTheory.NormOneVol.mul_principal_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:18:15.82625+00:00
-- url     : https://prove2.me/submissions/6cf66ffd-3913-484b-a3e4-f7789637e5e0

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable {E : Type} [Field E] [NumberField E]
open scoped nonZeroDivisors
namespace GlobalTheory.NormOneVol
theorem _root_.solution (I J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (c : Eˣ) :
    I * toPrincipalIdeal (𝓞 E) E c = J ↔
      ∀ t : E, (c : E) * t ∈ (J : FractionalIdeal (𝓞 E)⁰ E) ↔ t ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by
  rw [← Units.val_inj, Units.val_mul, coe_toPrincipalIdeal, mul_comm]
  constructor
  · intro h t
    rw [← h, FractionalIdeal.mem_singleton_mul]
    refine ⟨?_, fun ht => ⟨t, ht, rfl⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [mul_left_cancel₀ c.ne_zero e]
  · intro h
    ext t
    rw [FractionalIdeal.mem_singleton_mul]
    refine ⟨?_, fun ht => ⟨(c : E)⁻¹ * t, (h _).1 (by rwa [mul_inv_cancel_left₀ c.ne_zero]), by
      rw [mul_inv_cancel_left₀ c.ne_zero]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
end GlobalTheory.NormOneVol
