-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.ev_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:24:46.764465+00:00
-- url     : https://prove2.me/submissions/dcd5e4be-2355-4a13-a435-0f664a351d1d

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_f3.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Assemble

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H Y : Type} [Group G] [Group H] [MulAction H Y]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (ρ : G →* H) {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) (c : ℝ) (y : Y) (z : Chn G m) :
    ev ρ (c • F) y z = c * ev ρ F y z := by
  unfold ev
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun g _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
end PositivityTheory.KB.AffineStabilizerVanishing
