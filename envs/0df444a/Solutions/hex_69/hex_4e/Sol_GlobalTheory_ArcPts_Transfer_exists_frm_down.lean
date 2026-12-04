-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.exists_frm_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:42:21.243452+00:00
-- url     : https://prove2.me/submissions/32494188-ab58-4501-98ae-81f4b94ee8b2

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
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) {τ : L.ι → R} (h : IsFrm L (x ≫ F) τ) :
    ∃ τ', IsFrm L' x τ' ∧ FrmRel w x τ τ' := by
  obtain ⟨j₀, hj₀⟩ := exists_chart hL (F (x (cpt R)))
  have key : ∀ k, x (cpt R) ∈ L'.U k → wv w x j₀ k * (Ring.inverse (wv w x j₀ k) * τ j₀) = τ j₀ := fun k hk =>
    Ring.mul_inverse_cancel_left _ _ (isUnit_wv hj₀ hk)
  refine ⟨fun k => Ring.inverse (wv w x j₀ k) * τ j₀, ⟨fun k hk => ?_, fun k k' hk => ?_⟩, fun j k hjk => ?_⟩
  · exact (isUnit_wv hj₀ ((top_le_iff_cpt _ _).1 hk)).ringInverse.mul (h.1 j₀ ((top_le_iff_cpt _ _).2 hj₀))
  · have hk := (top_le_iff_cpt _ _).1 hk
    refine (isUnit_wv (w := w) hj₀ hk.1).mul_left_cancel ?_
    beta_reduce
    rw [key k hk.1, ← mul_assoc, wv_right hw hL hj₀ hk.1 hk.2, key k' hk.2]
  · obtain ⟨hj, hk⟩ := div_iff.1 hjk
    beta_reduce
    rw [wv_left hw hL' hj hj₀ hk, mul_assoc, key k hk]
    exact h.2 j j₀ ((top_le_iff_cpt _ _).2 ⟨hj, hj₀⟩)
end GlobalTheory.ArcPts.Transfer
