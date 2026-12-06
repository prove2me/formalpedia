-- Prove2me | solution 1 for GlobalTheory.MidJacTransport.continuous_glEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:33:26.594816+00:00
-- url     : https://prove2.me/submissions/b75a2fc8-c220-406e-9436-6f1df4626c76

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetFieldIsoTransport
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.MidJacTransport
open GlobalTheory.FieldTransportInd GlobalTheory.ThK.DetProd
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
namespace GlobalTheory.MidJacTransport
theorem _root_.solution (ψ : K ≃+* L) (hψ : Continuous ψ) {N : ℕ} :
    Continuous (GlobalTheory.LFun.SplitTie.glEquiv N ψ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun g : GL (Fin N) K => (g : Matrix (Fin N) (Fin N) K).map ψ
    exact Units.continuous_val.matrix_map hψ
  · show Continuous fun g : GL (Fin N) K => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).map ψ
    exact Units.continuous_coe_inv.matrix_map hψ
end GlobalTheory.MidJacTransport
