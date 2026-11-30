-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Conn.isBase_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:24.704038+00:00
-- url     : https://prove2.me/submissions/39159ed2-474b-4906-a2d3-2e22894abc63

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.Conn
namespace UpperTheory.V.AlgebraTools.Conn
theorem _root_.solution (K : Type) [Field K] : IsBase K where
  dom := inferInstance
  normal := inferInstance
  cm := ⟨inferInstance, 0, by simp [ringKrullDim_eq_zero_of_field], [], rfl, by simp,
    RingTheory.Sequence.IsRegular.nil K K⟩
  complete := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
end UpperTheory.V.AlgebraTools.Conn
