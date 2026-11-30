-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.card_of_isFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:50:35.898025+00:00
-- url     : https://prove2.me/submissions/d8aadaa5-f525-4c42-bbf5-c2d89441d78b

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
namespace Formalism.MainNotions.V.Pf.V2
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module O M]
    (h : IsFiniteLength O M) :
    Finite M ∧ ∃ n : ℕ, Module.length O M = n ∧ Nat.card M = Nat.card (ResidueField O) ^ n := by
  induction h with
  | of_subsingleton =>
    refine ⟨inferInstance, 0, ?_, ?_⟩
    · simp [Module.length_eq_zero]
    · simp
  | @of_simple_quotient M _ _ N hs _ ih =>
    obtain ⟨hfin, n, hn, hc⟩ := ih
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    have hIm : I = maximalIdeal O := IsLocalRing.eq_maximalIdeal hI
    subst hIm
    have hq : Nat.card (M ⧸ N) = Nat.card (ResidueField O) := Nat.card_congr e.toEquiv
    have hfq : Finite (M ⧸ N) := Finite.of_equiv (ResidueField O) e.symm.toEquiv
    have hcard : Nat.card M = Nat.card (M ⧸ N) * Nat.card N :=
      (Submodule.card_eq_card_quotient_mul_card N).trans (mul_comm _ _)
    have hfM : Finite M := by
      apply Nat.finite_of_card_ne_zero
      rw [hcard, hq, hc]
      have : Nat.card (ResidueField O) ≠ 0 := Nat.card_pos.ne'
      positivity
    refine ⟨hfM, n + 1, ?_, ?_⟩
    · have := Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.injective_subtype _)
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ N)
      rw [this, hn, Module.length_eq_one O (M ⧸ N)]
      norm_cast
    · rw [hcard, hq, hc, pow_succ, mul_comm]
end Formalism.MainNotions.V.Pf.V2
