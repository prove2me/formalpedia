-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.TwC.qC_evX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:23:41.562939+00:00
-- url     : https://prove2.me/submissions/e6bc5407-5c38-4982-afa8-98e6b932b231

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
import Theorems.hex_e1.hex_01.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_qC_sigX
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_evX_cInd
import Theorems.hex_b4.hex_40.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_evX_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (f : XS τ σ) (g y : Mir k ((i + 1) + t + 1)) (c : Fin (i + 1) → k) (e : Fin (t + 1) → k)
    (hk : ∀ d, dEmb k i t d * y * g =
      uG (i + 1) (t + 1) (Fin.append c (0 : Fin (t + 1) → k)) * (dEmb k i t (d + e) * y)) (d : Fin (t + 1) → k) :
    qC τ σ (evX (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) g f) (dEmb k i t d * y)) =
      qC τ σ (evX f (dEmb k i t (d + e) * y)) := by
  have h1 : evX (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) g f) (dEmb k i t d * y) =
      evX f (uG (i + 1) (t + 1) (Fin.append c (0 : Fin (t + 1) → k)) * (dEmb k i t (d + e) * y)) :=
    (evX_cInd τ σ f g _).trans (congrArg _ (hk d))
  have h2 := evX_mul τ σ f ⟨uG (i + 1) (t + 1) (Fin.append c (0 : Fin (t + 1) → k)), uG_mem_H _ _ c⟩
    (dEmb k i t (d + e) * y)
  exact (congrArg (qC τ σ) (h1.trans h2)).trans (qC_sigX τ σ c _)
end GlobalTheory.CompanionTheory.BZPhiPG.TwC
