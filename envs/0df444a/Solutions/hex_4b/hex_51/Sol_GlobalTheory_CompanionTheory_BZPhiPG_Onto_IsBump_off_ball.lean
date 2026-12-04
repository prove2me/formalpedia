-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.IsBump.off_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:46:05.804087+00:00
-- url     : https://prove2.me/submissions/49407f53-402c-4512-a1af-d33190cef620

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_5d.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothSubrepCompactInductionSpanStatement
import Definitions.hex_92.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompactStatement
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupsBasisNhdsStatement
import Definitions.hex_09.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedEmbeddingMemCongruenceIffStatement
import Definitions.hex_e5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCongruenceFactorizationStatement
import Definitions.hex_fe.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentBallMemCongruenceStatement
import Definitions.hex_8b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpSectionValueLocalIntegralStatement
import Definitions.hex_0c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedNearIdentityStatement
import Definitions.hex_1b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjective
import Theorems.hex_a9.hex_39.Thm_GlobalTheory_T_unipotent_ball_mem_congruence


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Onto
open ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)} {s : kˣ} {hs : valuation k (s : k) ≤ 1} {w : τ.V ⊗[ℂ] σ.V}
  {F : XS τ σ}
namespace GlobalTheory.CompanionTheory.BZPhiPG.Onto
namespace IsBump
theorem _root_.solution (hF : IsBump s hs w F) (d : Fin (t + 1) → k) (hd : ¬ ∀ j, d j ∈ GlobalTheory.SplitWeil.cball s) :
    evX F (dEmb k i t d) = 0 := by
  refine hF.zero _ fun ⟨a, x, hx, e⟩ => hd ((GlobalTheory.T.unipotent_ball_mem_congruence k i t s hs d).2 a a.2 x hx ?_)
  rw [e, mul_one]
end IsBump
end GlobalTheory.CompanionTheory.BZPhiPG.Onto
