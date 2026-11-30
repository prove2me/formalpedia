-- Prove2me | solution 1 for Formalism.L2.Th1.GD.sum_sum_prod_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:37.782403+00:00
-- url     : https://prove2.me/submissions/310bd964-2b7c-432c-a368-60f7fc5a2e17

import Definitions.hex_3c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementG
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
import Theorems.hex_b0.hex_f9.Thm_Formalism_L2_Th1_GD_sum_sum_prod_two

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
theorem _root_.solution {K : Type} [CommRing K] {J₁ J₂ J₃ : Type} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (A : J₁ → J₁ → K) (B : J₂ → J₂ → K) (C : J₃ → J₃ → K) :
    ∑ j : J₁ × J₂ × J₃, ∑ k : J₁ × J₂ × J₃, A j.1 k.1 * (B j.2.1 k.2.1 * C j.2.2 k.2.2) =
      (∑ a, ∑ a', A a a') * ((∑ l, ∑ l', B l l') * (∑ r, ∑ r', C r r')) := by
  rw [sum_sum_prod_two A (fun j k : J₂ × J₃ => B j.1 k.1 * C j.2 k.2), sum_sum_prod_two B C]
end Formalism.L2.Th1.GD
