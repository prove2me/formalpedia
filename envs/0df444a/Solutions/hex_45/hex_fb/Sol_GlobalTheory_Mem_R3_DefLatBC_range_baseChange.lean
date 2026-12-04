-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.range_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:47.132756+00:00
-- url     : https://prove2.me/submissions/e85f245b-9e74-4b02-8af9-d3dfab8cec75

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_65.hex_57.Thm_GlobalTheory_Mem_R3_DefLatBC_map_baseChange
import Theorems.hex_eb.hex_cf.Thm_GlobalTheory_Mem_R3_DefLatBC_span_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (φ : K →+* K') {n n' d d' : ℕ} (C : Matrix (Fin n') (Fin n) K') (hC : Function.Surjective C.mulVec)
    (A : Matrix (Fin d') (Fin d) K')
    (L : Matrix (Fin d) (Fin n) K) (L' : Matrix (Fin d') (Fin n') K') (hL : L' * C = A * L.map φ) :
    LinearMap.range L'.mulVecLin = Submodule.span K' ((fun x : Fin d → K => A *ᵥ (fun k => φ (x k))) ''
        (LinearMap.range L.mulVecLin : Set (Fin d → K))) := by
  have h := map_baseChange (R := K) (R' := K') φ C A L L' hL ⊤
  rw [span_range, LinearMap.range_eq_top.2 (show Function.Surjective C.mulVecLin from hC), Submodule.map_top,
    Submodule.map_top] at h
  exact h
end GlobalTheory.Mem.R3.DefLatBC
