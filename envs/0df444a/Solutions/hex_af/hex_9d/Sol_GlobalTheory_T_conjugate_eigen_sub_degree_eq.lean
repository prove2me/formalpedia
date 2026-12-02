-- Prove2me | solution 1 for GlobalTheory.T.conjugate_eigen_sub_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:08:44.781621+00:00
-- url     : https://prove2.me/submissions/e5ce1b28-a574-40c5-b922-5bea2eea181d

import Mathlib
import Definitions.hex_e6.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_db.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEqStatement
import Theorems.hex_84.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Crv_ConjEq_subDeg_eig_conj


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
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p] (O k S : Type) [CommRing O] [StarRing O] [Field k] [Algebra k K] [Fintype S] (χ : S → (O →+* k)) (d : ℕ) (D : ConjData C p O d), IsSplit χ → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ s t : S, (∀ a, χ t a = χ s (star a)) → subDeg C D.lie (eig (fun a => Matrix.toLin' (D.ρ a)) (fun a => algebraMap k K (χ s a))) = subDeg C D.lie (eig (fun a => Matrix.toLin' (D.ρ a)) (fun a => algebraMap k K (χ t a))) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.subDeg_eig_conj | exact GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.subDeg_eig_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.subDeg_eig_conj <;> assumption)
end _root_.GlobalTheory.T
