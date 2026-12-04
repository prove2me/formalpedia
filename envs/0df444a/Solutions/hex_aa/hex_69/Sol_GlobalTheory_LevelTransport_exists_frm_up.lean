-- Prove2me | solution 1 for GlobalTheory.LevelTransport.exists_frm_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:34.27043+00:00
-- url     : https://prove2.me/submissions/eda1d644-412e-40d2-8d2e-5b6805cf5586

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_62.hex_8d.Thm_GlobalTheory_LevelTransport_isUnit_wv
import Theorems.hex_ae.hex_ac.Thm_GlobalTheory_LevelTransport_exists_chart_pt
import Theorems.hex_0c.hex_c9.Thm_GlobalTheory_LevelTransport_wv_trans
import Theorems.hex_80.hex_d0.Thm_GlobalTheory_LevelTransport_valR_g_self
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {X X' Z Z' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R]
variable [IsLocalRing R]
namespace GlobalTheory.LevelTransport
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) {x : Sp R ⟶ X'}
    {τ' : L'.ι → R} (h : IsFrm L' x τ') : ∃ τ, IsFrm L (x ≫ F) τ ∧ FrmRel w x τ τ' := by
  obtain ⟨k', hk'⟩ := exists_chart_pt hL' x
  refine ⟨fun j => wv w x j k' * τ' k', ⟨fun j hj => (isUnit_wv w hj hk').mul (h.1 k' hk'), fun j k hjk => ?_⟩,
    fun j j' hj hj' => ?_⟩
  · have e := wv_trans hw (fun _ hz => (hjk hz).1) (fun _ hz => (hjk hz).2) hk' hk'
    rw [valR_g_self hL' hk', _root_.mul_one] at e
    simp only [e, _root_.mul_assoc]
  · have e := wv_trans hw hj hj hj' hk'
    rw [valR_g_self hL hj, _root_.one_mul] at e
    rw [h.2 j' k' (fun _ hz => ⟨hj' hz, hk' hz⟩), ← _root_.mul_assoc, e]
end GlobalTheory.LevelTransport
