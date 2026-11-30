-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.adelicMatrixFourier_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:21.557143+00:00
-- url     : https://prove2.me/submissions/6f6b5870-1cf5-4d97-b656-f88c3cabb559

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Theorems.hex_ba.hex_45.Thm_GroundTheory_Automorphic_GJMatrix_comp_perm_mem_schwartzBruhatPi
import Theorems.hex_5b.hex_d2.Thm_GroundTheory_Automorphic_GJMatrix_mem_matrixSchwartzBruhat
import Theorems.hex_a0.hex_dd.Thm_GroundTheory_Automorphic_GJMatrix_coordFun_adelicMatrixFourier
import Theorems.hex_34.hex_17.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_mem_schwartzBruhatPi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) : adelicMatrixFourier K Φ ∈ matrixSchwartzBruhat K n := by
  rw [mem_matrixSchwartzBruhat]
  change coordFun (adelicMatrixFourier K Φ) ∈ _
  rw [coordFun_adelicMatrixFourier]
  exact comp_perm_mem_schwartzBruhatPi (Equiv.prodComm (Fin n) (Fin n))
    (adelicFourierPi_mem_schwartzBruhatPi (F := coordFun Φ) hΦ)
end GroundTheory.Automorphic.GJMatrix
