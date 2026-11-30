-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocO.inv_mulVec_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:12.379511+00:00
-- url     : https://prove2.me/submissions/a359444b-92e6-440c-8f47-3c1b1c04114d

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
import Theorems.hex_c2.hex_a3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_piPerm_last
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.MirFourier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocO
theorem _root_.solution (i t : ℕ) (m : Mir k ((i + 1) + t)) (w : Fin ((i + 1) + t + 1) → k) :
    ((((wGL k i t * (m : GL (Fin ((i + 1) + t + 1)) k))⁻¹ : GL (Fin ((i + 1) + t + 1)) k) :
      Matrix (Fin ((i + 1) + t + 1)) (Fin ((i + 1) + t + 1)) k).mulVec w) (Fin.last _) =
      w (Fin.castAdd (t + 1) (Fin.last i)) := by
  rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hm : ((m : GL (Fin ((i + 1) + t + 1)) k))⁻¹ ∈ Mir k ((i + 1) + t) := inv_mem m.2
  rw [mulVec_last_of_mem k _ hm]
  show ((Equiv.Perm.permMatrix k (piPerm i t)).mulVec w) (Fin.last _) = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec, Function.comp, piPerm_last]
end GlobalTheory.CompanionTheory.BZPhiPG.LocO
