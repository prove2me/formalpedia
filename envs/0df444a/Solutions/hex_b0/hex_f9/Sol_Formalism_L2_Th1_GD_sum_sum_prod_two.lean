-- Prove2me | solution 1 for Formalism.L2.Th1.GD.sum_sum_prod_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:19:06.924428+00:00
-- url     : https://prove2.me/submissions/ae0722e0-5157-48b5-b314-5156fdbe98a7

import Definitions.hex_3c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementG
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor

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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
namespace Formalism.L2.Th1.GD
theorem _root_.solution {K : Type} [CommRing K] {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (A : J₁ → J₁ → K) (B : J₂ → J₂ → K) :
    ∑ j : J₁ × J₂, ∑ k : J₁ × J₂, A j.1 k.1 * B j.2 k.2 =
      (∑ a, ∑ a', A a a') * (∑ l, ∑ l', B l l') := by
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
end Formalism.L2.Th1.GD
