-- Prove2me | solution 1 for GlobalTheory.CodimDual.loc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:13.57314+00:00
-- url     : https://prove2.me/submissions/45dde2f2-a836-4249-b2bd-dd6307f34dfc

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
namespace GlobalTheory.CodimDual
theorem _root_.solution {B : Type} [CommRing B] (Q : Ideal B) [hQ : Q.IsPrime] (s : B)
    (hs : ∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) (n : ℕ) :
    ∀ y ∈ Q ^ n, ∃ c r : B, r ∉ Q ∧ r * y = c * s ^ n := by
  induction n with
  | zero => exact fun y _ => ⟨y, 1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, by simp⟩
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro m hm x hx
      obtain ⟨c, r, hr, e⟩ := ih m hm
      obtain ⟨c', r', hr', e'⟩ := hs x hx
      refine ⟨c * c', r * r', fun h => (hQ.mem_or_mem h).elim hr hr', ?_⟩
      linear_combination (r' * x) * e + (c * s ^ n) * e'
    · rintro x x' ⟨c, r, hr, e⟩ ⟨c', r', hr', e'⟩
      refine ⟨r' * c + r * c', r * r', fun h => (hQ.mem_or_mem h).elim hr hr', ?_⟩
      linear_combination r' * e + r * e'
end GlobalTheory.CodimDual
