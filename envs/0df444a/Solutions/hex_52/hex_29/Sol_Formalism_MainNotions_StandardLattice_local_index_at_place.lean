-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.local_index_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:31.656059+00:00
-- url     : https://prove2.me/submissions/449055ce-36da-4edb-b956-a7dd660e80a8

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Theorems.hex_c8.hex_27.Thm_Formalism_MainNotions_StandardLattice_triangular_number_identities
import Theorems.hex_b3.hex_e1.Thm_Formalism_MainNotions_StandardLattice_add_two_mul_add_one_sq_expand
import Theorems.hex_7b.hex_df.Thm_Formalism_MainNotions_StandardLattice_index_exponent_identities
import Theorems.hex_7e.hex_ef.Thm_P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m : ℕ) (hm : 2 ≤ m) (hev : Even m) :
    (Fintype.card (GL (Fin k) F) : ℝ) / (Fintype.card F : ℝ) ^ (k * (k - 1) / 2) =
      (Fintype.card F : ℝ) ^ (k * (k + 1) / 2) * ∏ i ∈ range k, (1 - ((Fintype.card F : ℝ)⁻¹) ^ (i + 1)) ∧
    (Fintype.card (GL (Fin (k + m - 1)) F) : ℝ) /
        ((Fintype.card F : ℝ) ^ (((k + m - 1) ^ 2 - (k + 1) ^ 2 - 2 * (m / 2 - 1)) / 2) *
          (Fintype.card F : ℝ) ^ (k * (k - 1) / 2)) =
      (Fintype.card F : ℝ) ^ (((k + m - 1) ^ 2 + 3 * k + 1 + 2 * (m / 2 - 1)) / 2) *
        ∏ i ∈ range (k + m - 1), (1 - ((Fintype.card F : ℝ)⁻¹) ^ (i + 1)) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := triangular_number_identities k
  obtain ⟨t, rfl⟩ := hev
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hr : k + (s + 1 + (s + 1)) - 1 = k + 2 * s + 1 := by omega
  have hm2 : (s + 1 + (s + 1)) / 2 - 1 = s := by omega
  obtain ⟨h1, h2⟩ := index_exponent_identities k s A hA3
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : (k + 2 * s + 1) * (k + 2 * s + 1) =
      (2 * (s * k) + s + 2 * (s * s)) + A + (A + 3 * k + 1 + 2 * (s * k) + 3 * s + 2 * (s * s)) := by
    have hs := add_two_mul_add_one_sq_expand k s
    rw [sq] at hs
    omega
  rw [hr, hm2, h1, h2, hA1, hA2, card_GL_eq_pow_mul_prod', card_GL_eq_pow_mul_prod', hA3, hsq]
  constructor
  · rw [div_eq_iff (pow_pos hq _).ne']
    ring
  · rw [div_eq_iff (mul_pos (pow_pos hq _) (pow_pos hq _)).ne']
    ring
end Formalism.MainNotions.StandardLattice
