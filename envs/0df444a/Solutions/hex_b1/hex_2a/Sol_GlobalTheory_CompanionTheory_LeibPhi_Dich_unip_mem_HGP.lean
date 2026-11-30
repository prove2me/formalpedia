-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.Dich.unip_mem_HGP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:05:28.305559+00:00
-- url     : https://prove2.me/submissions/45f823d8-edd4-4ccc-a583-87ba977a5587

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_16.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomy
import Theorems.hex_03.hex_7b.Thm_GlobalTheory_CompanionTheory_LeibPhi_Dich_mem_mirabolicParabolic_of
import Theorems.hex_cc.hex_7d.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_unip_castSucc_castSucc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.Dich
open GlobalTheory.CompanionTheory.BZPhiPhi GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibPhi.Dich
theorem _root_.solution (m j : ℕ) (x : Mir k (m + (j + 1))) (v : Fin (m + (j + 1)) → k)
    (hx : (x : GL (Fin (m + (j + 1) + 1)) k) = unip k (m + (j + 1)) (Multiplicative.ofAdd v)) :
    x ∈ MirabolicParabolic k m (j + 1) := by
  refine mem_mirabolicParabolic_of m j x fun r c hr hc => ?_
  rw [hx]
  refine unip_castSucc_castSucc _ v _ _ ?_
  rintro rfl
  exact hr hc
end GlobalTheory.CompanionTheory.LeibPhi.Dich
