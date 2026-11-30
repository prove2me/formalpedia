-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.TwC.qC_intC_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:57.8117+00:00
-- url     : https://prove2.me/submissions/82109d98-7462-46d1-9259-748aeb355cb2

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
import Theorems.hex_8d.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_shift_abs
import Theorems.hex_ac.hex_89.Thm_GlobalTheory_T_locally_constant_compact_support_unipotent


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.TwC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
namespace GlobalTheory.CompanionTheory.BZPhiPG.TwC
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (f f' : XS τ σ) (y : Mir k ((i + 1) + t + 1))
    (e : Fin (t + 1) → k)
    (hpt : ∀ d, qC τ σ (evX f' (dEmb k i t d * y)) = qC τ σ (evX f (dEmb k i t (d + e) * y))) :
    qC τ σ (intC ψ f' y) = ((Circle.toUnits (ψ (e (Fin.last t))) : ℂˣ) : ℂ) • qC τ σ (intC ψ f y) :=
  shift_abs ψ hψ (qC τ σ) (GlobalTheory.T.locally_constant_compact_support_unipotent k i t τ σ f y).1 (GlobalTheory.T.locally_constant_compact_support_unipotent k i t τ σ f y).2
    (GlobalTheory.T.locally_constant_compact_support_unipotent k i t τ σ f' y).1 (GlobalTheory.T.locally_constant_compact_support_unipotent k i t τ σ f' y).2 e hpt
end GlobalTheory.CompanionTheory.BZPhiPG.TwC
