-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.apply_mkGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:05:09.865246+00:00
-- url     : https://prove2.me/submissions/3b0e1ffe-b79e-4eae-8e1f-12ed30ffe3c1

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e2.hex_e0.Thm_GlobalTheory_SchurExt_SmoothPart_mkGL_split
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_79.Thm_GlobalTheory_SchurExt_coe_mkGL
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution {k : ℕ} (φ : GA E k → ℂ) (N : Matrix (Fin k) (Fin k) (Ad E)) (h : IsUnit N.det) :
    φ (mkGL N) = chart φ (finGL E k (mkGL (N.map (pFin E)))) (toL (N.map (pInf E))) := by
  have hi : IsUnit (N.map (pInf E)).det := by rw [show (N.map _).det = _ from (RingHom.map_det _ N).symm]; exact h.map _
  rw [mkGL_split N h, infGL_comm, ← chart_val φ (finGL E k _) (mkGL (N.map (pInf E))), coe_mkGL hi]
end GlobalTheory.SchurExt.SmoothPart
