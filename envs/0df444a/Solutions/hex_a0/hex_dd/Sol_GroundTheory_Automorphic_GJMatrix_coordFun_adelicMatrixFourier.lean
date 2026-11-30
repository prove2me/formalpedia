-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.coordFun_adelicMatrixFourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:08.820135+00:00
-- url     : https://prove2.me/submissions/598d0ba4-4bff-4d42-9e49-74226ea06f14

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Theorems.hex_f9.hex_f9.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_eq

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
theorem _root_.solution (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) :
    coordFun (adelicMatrixFourier K Φ) =
      fun z ↦ adelicFourierPi K (coordFun Φ) (fun p ↦ z p.swap) := by
  funext z
  rw [coordFun, adelicMatrixFourier_eq]
  rfl
end GroundTheory.Automorphic.GJMatrix
