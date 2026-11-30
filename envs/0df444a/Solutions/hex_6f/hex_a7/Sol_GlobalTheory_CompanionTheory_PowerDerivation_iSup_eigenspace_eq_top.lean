-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PowerDerivation.iSup_eigenspace_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:39.671643+00:00
-- url     : https://prove2.me/submissions/b2457919-4575-44f6-afbe-803b233576cd

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
namespace GlobalTheory.CompanionTheory.PowerDerivation
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (R : Type) [AddCommGroup R] [Module k R] [Module.Finite k R]
    (T : Module.End k R) (h : ∀ a : R, (⇑T)^[p] a = T a) :
    ⨆ μ : k, T.eigenspace μ = ⊤ := by
  have hsep : (X ^ p - X : k[X]).Separable := galois_poly_separable p p dvd_rfl
  have h0 : aeval T (X ^ p - X : k[X]) = 0 := by
    ext a
    simp [Module.End.pow_apply, h a]
  have hss : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree h0
  have := Module.End.iSup_maxGenEigenspace_eq_top T
  simpa [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using this
end GlobalTheory.CompanionTheory.PowerDerivation
