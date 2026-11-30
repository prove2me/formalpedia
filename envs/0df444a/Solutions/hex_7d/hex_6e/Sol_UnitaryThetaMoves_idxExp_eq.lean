-- Prove2me | solution 1 for UnitaryThetaMoves.idxExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:16.294134+00:00
-- url     : https://prove2.me/submissions/b5598b00-dc97-428b-9347-d36a711fb90d

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
namespace UnitaryThetaMoves
theorem _root_.solution (M₀ M₀' : ℕ) (a a' : ℤ) :
    idxExp M₀ M₀' a a' = ((2 * M₀' : ℕ) : ℤ) * a - ((2 * M₀ : ℕ) : ℤ) * a' := by
  unfold idxExp
  push_cast
  ring
end UnitaryThetaMoves
