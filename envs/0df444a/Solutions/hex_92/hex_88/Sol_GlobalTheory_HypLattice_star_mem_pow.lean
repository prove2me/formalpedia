-- Prove2me | solution 1 for GlobalTheory.HypLattice.star_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:14.23497+00:00
-- url     : https://prove2.me/submissions/dc256cb3-13a3-4801-a95e-3f380e64f362

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_HypLattice_star_mem_int
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_HypLattice_mem_one_iff_range
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.HypLattice
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} (hI : ∀ x ∈ I, star x ∈ I) (n : ℕ) :
    ∀ x ∈ I ^ n, star x ∈ I ^ n := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, mem_one_iff_range] at *
    exact star_mem_int hx
  | succ n ih =>
    intro x hx
    rw [pow_succ] at *
    refine FractionalIdeal.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [star_mul']
      exact FractionalIdeal.mul_mem_mul (ih a ha) (hI b hb)
    · rw [star_add]
      exact (I ^ n * I).1.add_mem ha hb
end GlobalTheory.HypLattice
