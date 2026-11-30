-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.padicValCardGeneralLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:05:30.077152+00:00
-- url     : https://prove2.me/submissions/9dfd8d06-5cf1-4494-90a8-bfa30ee37f90

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL
import Theorems.hex_b0.hex_79.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_padicValNat_prod_pow_sub
import Theorems.hex_89.hex_0c.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_card_GL_zmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution : GLCardVal := by
  unfold GLCardVal
  intro g g' r instg instg' hne
  have hg : g.Prime := instg.out
  have hg' : g'.Prime := instg'.out
  constructor
  · rw [card_GL_zmod, padicValNat_prod_pow_sub g g r hg.two_le, padicValNat_self,
      mul_one, Finset.sum_range_id, Finset.sum_eq_zero, add_zero]
    intro a ha
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have h1 : g ∣ g ^ a := dvd_pow_self g (by omega)
    have h2 : 1 ≤ g ^ a := Nat.one_le_pow _ _ hg.pos
    have h3 : g ∣ g ^ a - (g ^ a - 1) := by
      first
        | exact Nat.dvd_sub' h1 hd
        | exact Nat.dvd_sub h1 hd
    rw [Nat.sub_sub_self h2] at h3
    exact hg.one_lt.ne' (Nat.dvd_one.mp h3)
  · rw [card_GL_zmod, padicValNat_prod_pow_sub g g' r hg'.two_le]
    have h0 : padicValNat g g' = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd => hne ((Nat.prime_dvd_prime_iff_eq hg hg').mp hd)
    rw [h0, mul_zero, zero_add]
end Formalism.IrreducibleCountingLemmas.WindowSums
