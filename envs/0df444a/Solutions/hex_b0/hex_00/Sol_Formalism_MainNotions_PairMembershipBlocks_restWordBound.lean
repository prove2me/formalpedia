-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.restWordBound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:50:03.418156+00:00
-- url     : https://prove2.me/submissions/5b371fcc-1d5b-4e4e-82d2-571f1c4ecc55

import Theorems.hex_c3.hex_5f.Thm_Formalism_MainNotions_PairMembershipBlocks_wordBoundStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestWordBound D CLa Ck Crk Cdeg := by
  intro _
  exact ⟨16, by norm_num, fun C hC => Formalism.MainNotions.PairMembershipBlocks.wordBoundStep C CLa hC⟩
