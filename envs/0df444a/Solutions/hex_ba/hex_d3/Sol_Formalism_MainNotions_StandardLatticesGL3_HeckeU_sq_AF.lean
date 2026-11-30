-- Prove2me | solution 1 for Formalism.MainNotions.StandardLatticesGL3.HeckeU.sq_AF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:57.141151+00:00
-- url     : https://prove2.me/submissions/b0e87b34-505c-4a74-9613-4a8a3da3dbe0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
namespace Formalism.MainNotions.StandardLatticesGL3
namespace HeckeU
theorem _root_.solution {D : D7} {N : ℕ} (χ : HeckeU D N) (t : (AE D)ˣ) (ht : sgU D t = t) : χ.f t ^ 2 = 1 := by
  have h := χ.norm t
  rw [ht, ← sq, map_pow] at h
  exact h
end HeckeU
end Formalism.MainNotions.StandardLatticesGL3
