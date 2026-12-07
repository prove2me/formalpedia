-- Prove2me | solution 1 for GlobalTheory.T.whittaker_rank_extension_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:35.809166+00:00
-- url     : https://prove2.me/submissions/549fe20a-6a90-4b91-97c5-c3061785e1ec

import Mathlib
import Definitions.hex_6b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBound
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_89.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientRealisedBySubrepsStatement
import Definitions.hex_df.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSubquotientIffWhittakerQuotientStatement
import Definitions.hex_4d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelSupDistributesSubrepsStatement
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoGenericSubquotientsImpossibleStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Theorems.hex_38.hex_44.Thm_GlobalTheory_CompanionTheory_GenUniq_nonempty_equiv_of_generic_subquotients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (N : ℕ) {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (ρ : Representation ℂ (GL (Fin N) k) V) (π : Representation ℂ (GL (Fin N) k) W₁) (σ : Representation ℂ (GL (Fin N) k) W₂), IsSmooth ρ → Module.rank ℂ (TwJacquet ρ (unipB k (Fin N)) (whitChar ψ N)) ≤ 1 → π.IsIrreducible → σ.IsIrreducible → IsSubquotient π ρ → IsSubquotient σ ρ → IsGenericFor ψ π → IsGenericFor ψ σ → Nonempty (π.Equiv σ) := by
  first | exact @GlobalTheory.CompanionTheory.GenUniq.nonempty_equiv_of_generic_subquotients | exact GlobalTheory.CompanionTheory.GenUniq.nonempty_equiv_of_generic_subquotients | (intros; apply GlobalTheory.CompanionTheory.GenUniq.nonempty_equiv_of_generic_subquotients <;> assumption)
end _root_.GlobalTheory.T
