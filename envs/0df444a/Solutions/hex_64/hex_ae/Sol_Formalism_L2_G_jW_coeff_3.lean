-- Prove2me | solution 3 for Formalism.L2.G.jW_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:48.803407+00:00
-- url     : https://prove2.me/submissions/f2d17268-9f39-477c-a043-fde6fb911d80

import Mathlib
import Definitions.hex_d9.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExistsSqEqIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ) [NeZero n]
omit [NeZero n]
theorem solution (x : WQ p n) (k : ℕ) : (jW p n x).coeff k = algebraMap (F1 p n) (F2 p n) (x.coeff k) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold algebraMap; try unfold x.coeff; first | rfl | omega | ring | norm_num | simp_all | grind)
