-- Prove2me | solution 1 for UpperTheory.Cb.Kun.Gr.big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:53.365857+00:00
-- url     : https://prove2.me/submissions/c2336690-4ee5-43e4-b44f-6f49379a2166

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
open UpperTheory.Cb.Kun.Gr
variable (G : Gr k V)
namespace UpperTheory.Cb.Kun.Gr
theorem _root_.solution {c : ℕ} (hc : G.N ≤ c) (a : V) : G.π c a = 0 := by
  rw [← G.sum a, map_sum]
  refine Finset.sum_eq_zero fun c' hc' => G.orth _ _ _ ?_
  have := Finset.mem_range.1 hc'
  omega
end UpperTheory.Cb.Kun.Gr
