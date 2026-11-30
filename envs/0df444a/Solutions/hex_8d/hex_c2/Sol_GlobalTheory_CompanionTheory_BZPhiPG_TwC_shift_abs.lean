-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.TwC.shift_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:44:15.896131+00:00
-- url     : https://prove2.me/submissions/94fc1a26-aef6-4123-90f7-3a9128d05bd0

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_T_smInt
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_smInt_shift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
variable {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CompanionTheory.BZPhiPG.TwC
theorem _root_.solution {t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (T : W →ₗ[ℂ] W')
    {F F' : (Fin (t + 1) → k) → W} (l : IsLocallyConstant F) (c : HasCompactSupport F)
    (l' : IsLocallyConstant F') (c' : HasCompactSupport F') (e : Fin (t + 1) → k)
    (hpt : ∀ d, T (F' d) = T (F (d + e))) :
    T (@GlobalTheory.CompanionTheory.Rodier.smInt _ _ (borel _) _ _ (muD k (t + 1)) (fun d => chi ψ d • F' d)) =
      ((Circle.toUnits (ψ (e (Fin.last t))) : ℂˣ) : ℂ) •
        T (@GlobalTheory.CompanionTheory.Rodier.smInt _ _ (borel _) _ _ (muD k (t + 1)) (fun d => chi ψ d • F d)) := by
  have lq : IsLocallyConstant (fun d => T (F d)) := l.comp (fun x => T x)
  have cq : HasCompactSupport (fun d => T (F d)) := c.comp_left (g := fun x => T x) (map_zero _)
  rw [T_smInt ψ hψ T l' c', T_smInt ψ hψ T l c, ← smInt_shift ψ hψ lq cq e]
  congr 1
  funext d
  rw [hpt]
end GlobalTheory.CompanionTheory.BZPhiPG.TwC
