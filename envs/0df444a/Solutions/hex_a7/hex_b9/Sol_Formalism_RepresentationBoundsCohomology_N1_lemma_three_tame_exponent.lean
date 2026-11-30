-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.lemma_three_tame_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:22.926061+00:00
-- url     : https://prove2.me/submissions/7efe8184-2855-4214-90c1-d19b1feb46cf

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : ProductBasisTameExponent := by
  intro A _ aa π π' w ℓ e s' H hℓ hes hπ' hH
  set a := ⌈((e * H : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ)⌉₊ with ha_def
  have ha : H ≤ s' * a := by
    have h1 : ((e * H : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ) ≤ a := Nat.le_ceil _
    have hpos : (0 : ℚ) < ((ℓ - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < ℓ - 1)
    rw [div_le_iff₀ hpos] at h1
    have h2 : e * H ≤ a * (ℓ - 1) := by exact_mod_cast h1
    rw [← hes] at h2
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h
        simp at hes
        omega
      · exact h
    exact Nat.le_of_mul_le_mul_left (by linarith [h2, mul_comm a (e * s'), mul_assoc e s' a]) he
  rw [hπ', mul_pow, ← pow_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  rw [hk, pow_add]
  exact aa.mul_mem_left _ (aa.mul_mem_right _ hH)
end Formalism.RepresentationBoundsCohomology.N1
