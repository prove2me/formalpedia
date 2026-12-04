-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.agree_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:04.500737+00:00
-- url     : https://prove2.me/submissions/503ba616-dd73-467f-a99b-a8fd214cfcb3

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
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {n : ℕ} {τ a : L.ι → R} {τ' a' : L'.ι → R} {r : R}
    (H : FrmRel w x τ τ') (H' : ∀ j k, F (x (cpt R)) ∈ L.U j → x (cpt R) ∈ L'.U k → a j = wv w x j k ^ n * a' k) :
    (∀ k, ⊤ ≤ x ⁻¹ᵁ L'.U k → a' k = r * τ' k ^ n) ↔ ∀ j, ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j → a j = r * τ j ^ n := by
  constructor
  · intro h j hj
    have hj := (top_le_iff_cpt _ _).1 hj
    obtain ⟨k, hk⟩ := exists_chart hL' (x (cpt R))
    rw [H' j k hj hk, H j k (div_iff.2 ⟨hj, hk⟩), h k ((top_le_iff_cpt _ _).2 hk)]
    ring
  · intro h k hk
    have hk := (top_le_iff_cpt _ _).1 hk
    obtain ⟨j, hj⟩ := exists_chart hL (F (x (cpt R)))
    refine ((isUnit_wv (w := w) hj hk).pow n).mul_left_cancel ?_
    rw [← H' j k hj hk, h j ((top_le_iff_cpt _ _).2 hj), H j k (div_iff.2 ⟨hj, hk⟩)]
    ring
end GlobalTheory.ArcPts.Transfer
