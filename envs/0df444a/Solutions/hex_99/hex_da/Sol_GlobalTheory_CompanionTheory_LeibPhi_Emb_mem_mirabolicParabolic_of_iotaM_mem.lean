-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.Emb.mem_mirabolicParabolic_of_iotaM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:06.799131+00:00
-- url     : https://prove2.me/submissions/0e8818d0-dc16-4f58-9039-34864bade19d

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolic
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_37.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowQMulOfMemQ
import Definitions.hex_b0.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactor
import Theorems.hex_f3.hex_4f.Thm_GlobalTheory_CompanionTheory_LeibPhi_Emb_mirProj_iotaM
import Theorems.hex_1c.hex_59.Thm_GlobalTheory_CompanionTheory_GPMem_mem_mirabolicParabolic_iff_mirabolicProj_mem_parabolic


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.Emb
open GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibPhi.Emb
theorem _root_.solution (m j : ℕ) (p : Mir k (m + j))
    (h : embedding₂ k (m + j) p ∈ MirabolicParabolic k m (j + 1)) : p ∈ MirabolicParabolic k m j := by
  have h1 := (GlobalTheory.CompanionTheory.GPMem.mem_mirabolicParabolic_iff_mirabolicProj_mem_parabolic k m (j + 1) (embedding₂ k (m + j) p)).1 h
  have e : mirabolicProjection k (m + (j + 1)) (embedding₂ k (m + j) p) = (p : GL (Fin (m + j + 1)) k) :=
    mirProj_iotaM (m + j) p
  rw [e] at h1
  exact h1
end GlobalTheory.CompanionTheory.LeibPhi.Emb
