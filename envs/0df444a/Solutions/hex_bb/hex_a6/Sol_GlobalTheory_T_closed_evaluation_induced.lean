-- Prove2me | solution 1 for GlobalTheory.T.closed_evaluation_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:12:06.127497+00:00
-- url     : https://prove2.me/submissions/b71340e0-73aa-4247-9be9-362dddd4ec76

import Mathlib
import Definitions.hex_11.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInduced
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_45.hex_3f.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_memC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (f : XS τ σ),
  ∃ y : cIndSpace (MirabolicParabolic k (i + 1) t) (sigC τ σ), (y : smoothPart (ind (MirabolicParabolic k (i + 1) t) (sigC τ σ))).1.1 = eC ψ f := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.MemC.memC | exact GlobalTheory.CompanionTheory.BZPhiPG.MemC.memC | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.MemC.memC <;> assumption)
end _root_.GlobalTheory.T
