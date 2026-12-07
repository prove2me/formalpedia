-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.lift_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:52.827264+00:00
-- url     : https://prove2.me/submissions/110d3e3c-6459-4591-aac4-ce6d9162a777

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_6c.hex_e4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertA
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_f0.hex_07.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInert
import Theorems.hex_69.hex_39.Thm_GlobalTheory_ThK_Dbl_Inert_dA_blk
import Theorems.hex_0d.hex_d6.Thm_GlobalTheory_ThK_Dbl_Inert_one_map
import Theorems.hex_f8.hex_48.Thm_GlobalTheory_ThK_Dbl_Inert_mat_lift2
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.LFun.InertChart PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt)
open GlobalTheory.Doubling (absE)
open GlobalTheory.Doubling (leviOf blkMat dblGram leviMat KeepsDiag)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} {Y : Spc F E n}
variable (hw : IsInertAt F E v w) {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E} (hc : IsConjAt σ h c)
  {a : GL (Fin n) (w.adicCompletion E)} (hH : cT c a.1 * ((incM F Y.J).map (piE h))ᵀ * a.1 = antiJ _ n)
namespace GlobalTheory.ThK.Dbl.Inert
theorem _root_.solution (x : GU c n) : IsEmb (lift1 hw hc hH x) 1 (lift2 hw hc hH (io1 c n x)) := by
  rw [IsEmb, mat_lift1, mat_lift2, show mat (1 : UA σ Y.J) = 1 from rfl]
  refine extW hw h ?_ ?_
  · rw [up_pi, Matrix.fromBlocks_map, zero_map, one_map, up_pi]
    exact dA_blk a _
  · rw [up_aw, Matrix.fromBlocks_map, zero_map, one_map, up_aw, Matrix.fromBlocks_one]
end GlobalTheory.ThK.Dbl.Inert
