-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.exists_frm_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:42:22.095397+00:00
-- url     : https://prove2.me/submissions/c4eccb1d-9fbe-4870-b45a-725decbd7a18

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_1f.hex_ab.Thm_GlobalTheory_ArcPts_Transfer_div_iff
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ArcPts_Transfer_isUnit_wv
import Theorems.hex_14.hex_37.Thm_GlobalTheory_ArcPts_Transfer_wv_left
import Theorems.hex_cf.hex_51.Thm_GlobalTheory_ArcPts_Transfer_wv_right
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) {τ' : L'.ι → R} (h : IsFrm L' x τ') :
    ∃ τ, IsFrm L (x ≫ F) τ ∧ FrmRel w x τ τ' := by
  obtain ⟨k₀, hk₀⟩ := exists_chart hL' (x (cpt R))
  refine ⟨fun j => wv w x j k₀ * τ' k₀, ⟨fun j hj => ?_, fun j j' hj => ?_⟩, fun j k hjk => ?_⟩
  · exact (isUnit_wv ((top_le_iff_cpt _ _).1 hj) hk₀).mul (h.1 k₀ ((top_le_iff_cpt _ _).2 hk₀))
  · have hj := (top_le_iff_cpt _ _).1 hj
    beta_reduce
    rw [← mul_assoc, ← wv_left hw hL' hj.1 hj.2 hk₀]
  · obtain ⟨hj, hk⟩ := div_iff.1 hjk
    beta_reduce
    rw [h.2 k k₀ ((top_le_iff_cpt _ _).2 ⟨hk, hk₀⟩), ← mul_assoc, wv_right hw hL hj hk hk₀]
end GlobalTheory.ArcPts.Transfer
