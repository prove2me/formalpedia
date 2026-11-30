-- Prove2me | solution 1 for GlobalTheory.T.short_exact_sub_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:28.141109+00:00
-- url     : https://prove2.me/submissions/070ca774-78b3-4eaa-8923-1e895ddb8564

import Mathlib
import Definitions.hex_62.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactSubDegreeBound
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_a1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactSubDegreeBoundStatement
import Theorems.hex_0b.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubDegSes_subDeg_ses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (V'' : Type) [AddCommGroup V''] [Module K V''] [FiniteDimensional K V''] (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (L'' : C.I → AddSubgroup V'') (f : V →ₗ[K] V') (g : V' →ₗ[K] V'') (X : Submodule K V'), IsBun C L' → ShortExact C L L' L'' f g → subDeg C L' X ≤ subDeg C L (X.comap f) + subDeg C L'' (X.map g) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.SubDegSes.subDeg_ses | exact GlobalTheory.CompanionTheory.Ar.Crv.SubDegSes.subDeg_ses | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.SubDegSes.subDeg_ses <;> assumption)
end _root_.GlobalTheory.T
