-- Prove2me | solution 1 for GlobalTheory.Branching.RankTwo.mult_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:08.412821+00:00
-- url     : https://prove2.me/submissions/348e4933-69c0-41f4-b2b6-3e6dade16c71

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_Branching_RankTwo_big_supp
import Theorems.hex_34.hex_17.Thm_GlobalTheory_Branching_RankTwo_supp_image
import Theorems.hex_64.hex_02.Thm_GlobalTheory_Branching_RankTwo_eq_zero_of_one
import Theorems.hex_f9.hex_6e.Thm_GlobalTheory_Branching_RankTwo_interlace_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}
namespace GlobalTheory.Branching.RankTwo
theorem _root_.solution (hs : Separates ι) (lam : DomWeight 2) (mu : DomWeight 1) (hn : ¬ Interlace h12 lam mu) :
    mult ι h12 lam mu = 0 := by
  rw [interlace_iff] at hn
  have : Subsingleton ((smallRep ι mu).IntertwiningMap (resRep ι h12 lam)) := by
    refine subsingleton_of_forall_eq 0 fun T => eq_zero_of_one lam mu T ?_
    apply Subtype.ext
    ext m
    by_contra hm
    have h1 := supp_image hs lam mu T m hm
    have h2 := (big_supp lam _ m hm).1
    push_cast at h2
    omega
  exact Module.finrank_zero_of_subsingleton
end GlobalTheory.Branching.RankTwo
