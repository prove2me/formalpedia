-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.existsUnique_sum_X_pow_mul_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:54.949317+00:00
-- url     : https://prove2.me/submissions/52297ea5-801c-4ef8-8719-ab201781d427

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Theorems.hex_f7.hex_14.Thm_DualFramesAlt_EigenUniformiser_coeff_sum_X_pow_mul_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution {s : ℕ} (hs : s ≠ 0) (g : PowerSeries O) :
    ∃! a : Fin s → PowerSeries O,
      g = ∑ i : Fin s, X ^ (i : ℕ) * PowerSeries.subst (X ^ s : PowerSeries O) (a i) := by
  refine ⟨fun i => mk fun m => coeff (s * m + i) g, ?_, ?_⟩
  · try beta_reduce
    ext k
    have hk : k = s * (k / s) + ((⟨k % s, Nat.mod_lt k (Nat.pos_of_ne_zero hs)⟩ : Fin s) : ℕ) :=
      (Nat.div_add_mod k s).symm
    rw [hk, coeff_sum_X_pow_mul_subst hs, coeff_mk]
  · intro b hb
    try beta_reduce at hb
    funext j
    ext m
    try beta_reduce
    rw [← coeff_sum_X_pow_mul_subst hs b j m, ← hb, coeff_mk]
end DualFramesAlt.EigenUniformiser
