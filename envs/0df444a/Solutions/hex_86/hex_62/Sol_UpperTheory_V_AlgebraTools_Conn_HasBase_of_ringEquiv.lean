-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Conn.HasBase.of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:22.762861+00:00
-- url     : https://prove2.me/submissions/5e6cf647-f513-4986-b3fb-588eb81f408b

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
namespace HasBase
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : HasBase R) : HasBase S := by
  obtain ⟨A, _, _, i, hA, hi, hf⟩ := h
  exact ⟨A, inferInstance, inferInstance, e.toRingHom.comp i, hA, e.injective.comp hi,
    (RingHom.Finite.of_surjective _ e.surjective).comp hf⟩
end HasBase
end UpperTheory.V.AlgebraTools.Conn
