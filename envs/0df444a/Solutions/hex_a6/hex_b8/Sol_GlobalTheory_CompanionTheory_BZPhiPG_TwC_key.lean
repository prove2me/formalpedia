-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.TwC.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:33.166077+00:00
-- url     : https://prove2.me/submissions/9daf245e-5889-43af-be3d-36c34ffc63cf

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
import Theorems.hex_02.hex_70.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_uG_add
import Theorems.hex_6f.hex_fb.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_uG_comm
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_append_split
import Theorems.hex_c8.hex_03.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_dEmb_eq
import Theorems.hex_09.hex_e8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_sEmb_mul_uG
import Theorems.hex_f9.hex_9c.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_dEmb_add
import Theorems.hex_04.hex_35.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_dEmb_add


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
namespace GlobalTheory.CompanionTheory.BZPhiPG.TwC
theorem _root_.solution {i t : ℕ} (m : Mir k ((i + 1) + t)) (v : Fin ((i + 1) + (t + 1)) → k) (d : Fin (t + 1) → k) :
    dEmb k i t d * sEmb k _ m * uG (i + 1) (t + 1) v =
      uG (i + 1) (t + 1) (Fin.append (keyC m v) (0 : Fin (t + 1) → k)) *
        (dEmb k i t (d + keyD m v) * sEmb k _ m) := by
  have hs := append_split (i + 1) (t + 1) (mv m v)
  rw [mul_assoc, sEmb_mul_uG, ← mul_assoc, ← mul_assoc, dEmb_add]
  conv_lhs => rw [hs, uG_add]
  rw [dEmb_eq, dEmb_eq]
  congr 1
  rw [← mul_assoc, ← mul_assoc, uG_comm]
  rfl
end GlobalTheory.CompanionTheory.BZPhiPG.TwC
