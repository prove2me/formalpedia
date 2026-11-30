-- Prove2me | solution 1 for GlobalTheory.NL.Twist.conv_mem_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:45.130614+00:00
-- url     : https://prove2.me/submissions/b54ed29d-3d64-470e-a5da-aab84b7c0ac9

import Mathlib
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_76.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Twist
variable {L M : Type} [Field L] [TopologicalSpace L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.Twist
theorem _root_.solution (w : PowerSeries L) (g : ℤ → M) (S : Submodule L M) (j : ℤ)
    (h : ∀ i : ℕ, g (j - i) ∈ S) : conv w g j ∈ S := by
  unfold conv
  exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem)
    (fun i => S.smul_mem _ (h i))
end GlobalTheory.NL.Twist
