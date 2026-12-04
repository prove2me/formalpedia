-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.continuous_of_mem_matrixSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:31:08.839185+00:00
-- url     : https://prove2.me/submissions/58ce9238-c9d4-44e6-96fe-72c25986df09

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Theorems.hex_f6.hex_9b.Thm_GroundTheory_Automorphic_GJMatrix_continuous_of_mem_schwartzBruhatPi
import Theorems.hex_5b.hex_d2.Thm_GroundTheory_Automorphic_GJMatrix_mem_matrixSchwartzBruhat
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) : Continuous Φ := by
  have hF := continuous_of_mem_schwartzBruhatPi (mem_matrixSchwartzBruhat.mp hΦ)
  have h : Φ = (fun z : Fin n × Fin n → 𝔸[K] => Φ (Matrix.of fun i j => z (i, j))) ∘
      (fun X : Matrix (Fin n) (Fin n) 𝔸[K] => fun p : Fin n × Fin n => X p.1 p.2) := rfl
  rw [h]
  exact hF.comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)
end GroundTheory.Automorphic.GJGlobal
