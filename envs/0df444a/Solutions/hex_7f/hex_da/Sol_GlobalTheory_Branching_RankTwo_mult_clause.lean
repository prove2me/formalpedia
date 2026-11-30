-- Prove2me | solution 1 for GlobalTheory.Branching.RankTwo.mult_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:24.742268+00:00
-- url     : https://prove2.me/submissions/e3e04ffc-948d-4a25-b8b5-5b5e4da52548

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_Branching_RankTwo_mult_zero
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Branching_RankTwo_mult_one
import Theorems.hex_9a.hex_97.Thm_GlobalTheory_Branching_RankTwo_separates_id
import Theorems.hex_a7.hex_c0.Thm_GlobalTheory_Branching_RankTwo_separates_unitary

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
theorem _root_.solution (lam : DomWeight 2) (mu : DomWeight 1) :
    ((Interlace h12 lam mu → mult (MonoidHom.id _) h12 lam mu = 1) ∧
      (¬ Interlace h12 lam mu → mult (MonoidHom.id _) h12 lam mu = 0)) ∧
    ((Interlace h12 lam mu → mult (unitaryIncl 1) h12 lam mu = 1) ∧
      (¬ Interlace h12 lam mu → mult (unitaryIncl 1) h12 lam mu = 0)) :=
  ⟨⟨mult_one separates_id lam mu, mult_zero separates_id lam mu⟩,
    ⟨mult_one separates_unitary lam mu, mult_zero separates_unitary lam mu⟩⟩
end GlobalTheory.Branching.RankTwo
