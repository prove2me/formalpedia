-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:14:31.638103+00:00
-- url     : https://prove2.me/submissions/3464e2c8-3262-469a-b34b-c71c51f91c7b

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatDegreeBound
theorem _root_.solution (K E : Type) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] : rootDiscr K ≤ rootDiscr E := by
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)
  have hE0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero E)
  have hN : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact hE0 key
  have hle : (discr K).natAbs ^ Module.finrank K E ≤ (discr E).natAbs := by
    rw [key]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hN)
  set n := Module.finrank ℚ K with hn
  set m := Module.finrank K E with hm
  have hnE : Module.finrank ℚ E = n * m := (Module.finrank_mul_finrank ℚ K E).symm
  have hnpos : 0 < n := Module.finrank_pos
  have hmpos : 0 < m := Module.finrank_pos
  have habsK : ((|discr K| : ℤ) : ℝ) = ((discr K).natAbs : ℝ) := (Nat.cast_natAbs _).symm
  have habsE : ((|discr E| : ℤ) : ℝ) = ((discr E).natAbs : ℝ) := (Nat.cast_natAbs _).symm
  rw [rootDiscr_def, rootDiscr_def, habsK, habsE, hnE]
  have hleR : (((discr K).natAbs : ℝ)) ^ (m : ℝ) ≤ ((discr E).natAbs : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  calc ((discr K).natAbs : ℝ) ^ (n : ℝ)⁻¹
      = (((discr K).natAbs : ℝ) ^ (m : ℝ)) ^ (((n * m : ℕ) : ℝ)⁻¹) := by
        rw [← Real.rpow_mul h0]
        congr 1
        push_cast
        field_simp
    _ ≤ ((discr E).natAbs : ℝ) ^ (((n * m : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hleR (by positivity)
end FlatDegreeBound
end GroundTheory.Heights₂.Heights.FlatTheorem
