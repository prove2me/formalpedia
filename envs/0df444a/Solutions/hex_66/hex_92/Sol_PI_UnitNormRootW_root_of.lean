-- Prove2me | solution 1 for PI.UnitNormRootW.root_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:10.663567+00:00
-- url     : https://prove2.me/submissions/440d0931-e2b2-43f2-bd9f-587a5f0478c0

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_78.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitNormRootW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.UnitNormRootW
theorem _root_.solution (hC : Formalism.L2.SG.IdCell.StarIsConj E) (ζ : (𝓞 E)ˣ)
    (h : star ((ζ : 𝓞 E) : E) * ((ζ : 𝓞 E) : E) = 1) : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 := by
  have hnorm : ∀ φ : E →+* ℂ, ‖φ ((ζ : 𝓞 E) : E)‖ = 1 := by
    intro φ
    have h1 := congrArg φ h
    rw [map_mul, hC φ, map_one, ← Complex.normSq_eq_conj_mul_self] at h1
    have h2 : ‖φ ((ζ : 𝓞 E) : E)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]; exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one E ℂ
    (RingOfIntegers.isIntegral_coe (ζ : 𝓞 E)) hnorm
  refine ⟨n, hn, Units.ext ?_⟩
  apply RingOfIntegers.coe_injective
  rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one]
  exact hpow
end PI.UnitNormRootW
