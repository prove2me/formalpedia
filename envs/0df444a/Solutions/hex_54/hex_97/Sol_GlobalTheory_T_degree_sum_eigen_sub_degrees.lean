-- Prove2me | solution 1 for GlobalTheory.T.degree_sum_eigen_sub_degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:28:23.079257+00:00
-- url     : https://prove2.me/submissions/e4c070cb-5a21-4c41-85ec-2bd4fda6ee75

import Mathlib
import Definitions.hex_95.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegrees
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_5e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegreesStatement
import Theorems.hex_13.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Crv_degree_eq_sum_eigen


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
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (O k S : Type) [CommRing O] [Field k] [Algebra k K] [Fintype S] [DecidableEq S] (χ : S → (O →+* k)), IsSplit χ → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ ρ : O →+* Module.End K V, IsBun C L → (∀ a, IsHom C L L (ρ a)) → deg C L = ∑ s, subDeg C L (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a))) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.degree_eq_sum_eigen | exact GlobalTheory.CompanionTheory.Ar.Crv.degree_eq_sum_eigen | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.degree_eq_sum_eigen <;> assumption)
end _root_.GlobalTheory.T
