-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.map_Xof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:36:01.826487+00:00
-- url     : https://prove2.me/submissions/35558e1f-6e2b-4de2-95e5-4ca427dfed23

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_0e.hex_1e.Thm_GlobalTheory_SchurExt_SmoothPart_map_inv_of
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (h : IsUnit (Dof M).det) :
    (Xof M).map p = Xof (M.map p) := by
  rw [Xof, Xof, Matrix.map_mul, map_inv_of p _ h]; rfl
end GlobalTheory.SchurExt.SmoothPart
