-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.mem_matrixSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:40.637208+00:00
-- url     : https://prove2.me/submissions/2a8d5f0d-c9a4-4f0a-8aa6-6e2d34355368

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz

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
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} :
    Φ ∈ matrixSchwartzBruhat K n ↔
      (fun z : Fin n × Fin n → 𝔸[K] ↦ Φ (Matrix.of fun i j ↦ z (i, j))) ∈
        schwartzBruhatPi K (Fin n × Fin n) :=
  Iff.rfl
end GroundTheory.Automorphic.GJMatrix
