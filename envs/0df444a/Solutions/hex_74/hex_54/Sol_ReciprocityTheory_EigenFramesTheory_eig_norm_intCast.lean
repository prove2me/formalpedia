-- Prove2me | solution 1 for ReciprocityTheory.EigenFramesTheory.eig_norm_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:44.564306+00:00
-- url     : https://prove2.me/submissions/848bdfef-096a-41e2-af3e-7db5599d1ed9

import Mathlib
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open ReciprocityTheory ReciprocityTheory.EigenFramesTheory
namespace ReciprocityTheory.EigenFramesTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : ‖(z : ℂ_[p])‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) z, norm_algebraMap']
  exact le_antisymm (Padic.norm_int_le_one z) (not_lt.mp fun h' => h (Padic.norm_intCast_lt_one_iff.mp h'))
end ReciprocityTheory.EigenFramesTheory
