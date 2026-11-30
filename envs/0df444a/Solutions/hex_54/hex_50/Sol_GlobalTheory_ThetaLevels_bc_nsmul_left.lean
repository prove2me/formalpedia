-- Prove2me | solution 1 for GlobalTheory.ThetaLevels.bc_nsmul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:59:26.370412+00:00
-- url     : https://prove2.me/submissions/c14bd094-f526-499b-a576-497bd046c862

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriples
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_InertSign_bc_add_left
import Theorems.hex_02.hex_cf.Thm_GlobalTheory_InertSign_bc_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaLevels
namespace GlobalTheory.ThetaLevels
theorem _root_.solution (D : D7) (T : Tor D) {N N' : ℕ} (n : ℕ) (x y : VC D N N') :
    bc D T (n • x) y = bc D T x y ^ n := by
  induction n with
  | zero => rw [zero_nsmul, bc_zero_left, pow_zero]
  | succ n ih => rw [succ_nsmul, bc_add_left, ih, pow_succ]
end GlobalTheory.ThetaLevels
