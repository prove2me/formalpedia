-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Hgt.graph_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:39.444616+00:00
-- url     : https://prove2.me/submissions/4d921f99-d2e7-4a9f-b592-246d29581aef

import Mathlib
import Definitions.hex_f5.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtExA
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
namespace GlobalTheory.ThK.Dbl
namespace Hgt
theorem _root_.solution {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (c : S →+* S) {g g' t t' : Matrix ι ι S} (hg : g * g' = 1)
    (ht : t' = g' * t) (hd : g'.det * c g'.det = 1) :
    (t.det * c t.det) • g = c t'.det • (t * t'.adjugate) ∧ (t.det * c t.det) • g' = c t.det • (t' * t.adjugate) := by
  constructor
  · have e : t = g * t' := by rw [ht, ← Matrix.mul_assoc, hg, Matrix.one_mul]
    conv_rhs => rw [e, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [ht, Matrix.det_mul, map_mul]
    congr 1
    linear_combination (-(t.det * c t.det)) * hd
  · rw [ht, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
end Hgt
end GlobalTheory.ThK.Dbl
