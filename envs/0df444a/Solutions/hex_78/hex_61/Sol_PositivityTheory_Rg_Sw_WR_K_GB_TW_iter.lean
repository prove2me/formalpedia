-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.K.GB.TW.iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:20.031224+00:00
-- url     : https://prove2.me/submissions/0e96c776-3fe1-4009-8fe4-a874418ce31c

import Mathlib
import Definitions.hex_40.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Lagr
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GBTwist
import Theorems.hex_08.hex_2c.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_TDelta_smooth
import Theorems.hex_4b.hex_fd.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_TDelta_supp
import Theorems.hex_ff.hex_ee.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_delta_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.K PositivityTheory.Rg.Sw.WR.K.GB
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR
open PositivityTheory.Rg.Sw.WR.K.GB.TW
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.K.GB.TW
theorem _root_.solution (z : ℂ) : ∀ (N : ℕ) (c : ℕ → E n → ℂ) (M : ℕ), (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j)) →
    (∀ j, M ≤ j → c j = 0) →
    Delta^[N] (fun y => W z y * ∑ j ∈ Finset.range M, z ^ j * c j y) =
      fun y => W z y * ∑ j ∈ Finset.range (M + n * N), z ^ j * (TDelta^[N] c) j y
  | 0, c, M, _, _ => by simp
  | N + 1, c, M, hc, hM => by
      rw [Function.iterate_succ_apply, delta_step z c M hc hM,
        solution z N (TDelta c) (M + n) (TDelta_smooth hc) (TDelta_supp hM), Function.iterate_succ_apply,
        show M + n + n * N = M + n * (N + 1) by ring]
end PositivityTheory.Rg.Sw.WR.K.GB.TW
