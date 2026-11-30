-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.exists_dual_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:10.239066+00:00
-- url     : https://prove2.me/submissions/fa1f0cdd-81d7-4c01-a84a-98d78ed0a5ba

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra GlobalTheory WithConv
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
  [Module.Finite k A]
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution {a : A} (h : a ≠ 0) : ∃ w : CartierDual k A, w a ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (CartierDual.eq_of_forall_apply (R := k) fun w => by simp [hc w])
end GlobalTheory.CompanionTheory.Ar.HopfCount
