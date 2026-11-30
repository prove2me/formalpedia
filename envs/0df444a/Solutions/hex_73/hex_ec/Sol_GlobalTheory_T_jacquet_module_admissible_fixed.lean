-- Prove2me | solution 1 for GlobalTheory.T.jacquet_module_admissible_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:06:11.774982+00:00
-- url     : https://prove2.me/submissions/c61c15a9-e32c-45c9-bdb4-ebf7d5e0dfa6

import Mathlib
import Definitions.hex_0f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleAdmissibleFixed
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_5a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleAdmissibleFixedStatement
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_CompanionTheory_Jacquet_finiteDimensional_fixed_jac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (hd : ∑ _a : Fin n, 1 = n) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsAdmissible π → PositivityTheory.Lbc.C0 k → PositivityTheory.Lbc.C3 k → ∀ m, 1 ≤ m → FiniteDimensional ℂ ↥(fixed (jac (stdBlocks (fun _ : Fin n => 1) hd) π) (PositivityTheory.Lbc.KM k n (Zls.Km k n m) (fun _ : Fin n => 1) hd)) := by
  first | exact @GlobalTheory.CompanionTheory.Jacquet.finiteDimensional_fixed_jac | exact GlobalTheory.CompanionTheory.Jacquet.finiteDimensional_fixed_jac | (intros; apply GlobalTheory.CompanionTheory.Jacquet.finiteDimensional_fixed_jac <;> assumption)
end _root_.GlobalTheory.T
