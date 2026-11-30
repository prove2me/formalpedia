-- Prove2me | solution 1 for GlobalTheory.T.lattice_basis_adapted_to_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:14.073076+00:00
-- url     : https://prove2.me/submissions/040f24e1-6437-437c-8efd-0f46579c3707

import Mathlib
import Definitions.hex_9d.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspace
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_f0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspaceStatement
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Crv_LatAdapted_exists_adapted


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
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] (i : C.I) (n : ℕ) (b : Module.Basis (Fin n) K V) (L : AddSubgroup V) (W : Submodule K V), IsLatOf C i b L → ∃ (bW : Module.Basis (Fin (Module.finrank K W)) K W) (bQ : Module.Basis (Fin (Module.finrank K (V ⧸ W))) K (V ⧸ W)) (b' : Module.Basis (Fin (Module.finrank K W + Module.finrank K (V ⧸ W))) K V), IsLatOf C i b' L ∧ IsLatOf C i bW (L.comap W.subtype.toAddMonoidHom) ∧ IsLatOf C i bQ (L.map W.mkQ.toAddMonoidHom) ∧ (∀ j, b' (Fin.castAdd _ j) = bW j) ∧ ∀ j, W.mkQ (b' (Fin.natAdd _ j)) = bQ j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted.exists_adapted | exact GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted.exists_adapted | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted.exists_adapted <;> assumption)
end _root_.GlobalTheory.T
