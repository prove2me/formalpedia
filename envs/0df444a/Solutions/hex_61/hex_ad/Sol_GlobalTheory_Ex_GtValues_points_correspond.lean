-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.points_correspond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:14.303894+00:00
-- url     : https://prove2.me/submissions/e3b6ac89-8550-4a89-972c-2dcaca1662e2

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_Ex_GtValues_exists_val
import Theorems.hex_38.hex_ab.Thm_GlobalTheory_Ex_GtValues_val_unique
import Theorems.hex_99.hex_2c.Thm_GlobalTheory_Ex_GtValues_exists_pt
import Theorems.hex_6a.hex_0b.Thm_GlobalTheory_Ex_GtValues_pt_unique
import Theorems.hex_f9.hex_5e.Thm_GlobalTheory_Ex_GtValues_isAdd_val
import Theorems.hex_5b.hex_dc.Thm_GlobalTheory_Ex_GtValues_isIota_val
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Ex_GtValues_isNsmul_val
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {N : NumD F} (ν : NumOf D F N) (y : Sp F)
namespace GlobalTheory.Ex.GtValues
theorem _root_.solution : BrGtSt := by
  intro R _ _ D _ _ F _ _ _ N ν
  refine ⟨fun g => ?_, fun c => ?_, fun _ _ _ _ _ _ => isAdd_val ν, fun _ _ _ => isIota_val ν, fun k => ⟨fun p => ?_, fun q => ?_,
    fun p p' q q' h h' => ?_⟩⟩
  · obtain ⟨c, h⟩ := exists_val ν g
    exact ⟨c, h, fun _ h' => val_unique ν h' h⟩
  · obtain ⟨g, h⟩ := exists_pt ν c
    exact ⟨g, h, fun _ h' => pt_unique ν h' h⟩
  · obtain ⟨c, hc⟩ := exists_val ν p.g
    obtain ⟨g', hn, hi⟩ := p.eq
    obtain ⟨c', hc'⟩ := exists_val ν g'
    rw [← ν.eX.apply_symm_apply p.y] at hi
    refine ⟨⟨(Multiplicative.ofAdd (ν.eX.symm p.y), c),
      ((isNsmul_val ν k hc hc').1 hn).symm.trans ((isIota_val ν hc').1 hi)⟩, ⟨ν.eX.apply_symm_apply _, hc⟩, fun q hq => ?_⟩
    exact Subtype.ext (Prod.ext (ν.eX.eq_symm_apply.2 hq.1) (val_unique ν hq.2 hc))
  · obtain ⟨g, hg⟩ := exists_pt ν q.1.2
    obtain ⟨g', hg'⟩ := exists_pt ν (q.1.2 ^ k)
    exact ⟨⟨ν.eX q.1.1.toAdd, g, g', (isNsmul_val ν k hg hg').2 rfl, (isIota_val ν hg').2 q.2⟩, rfl, hg⟩
  · refine ν.eX.surjective.exists.trans (exists_congr fun z => and_congr ?_ ?_)
    · rw [← h.1, ← h'.1, ← map_nsmul, ← map_add]; exact ν.eX.injective.eq_iff
    · obtain ⟨g, hg⟩ := exists_pt ν (N.io z)
      refine ⟨fun ⟨g', hi, ha⟩ => ?_, fun e => ⟨g, (isIota_val ν hg).2 rfl, (isAdd_val ν h.2 hg h'.2).2 e⟩⟩
      obtain ⟨c', hc'⟩ := exists_val ν g'
      rw [← (isIota_val ν hc').1 hi]
      exact (isAdd_val ν h.2 hc' h'.2).1 ha
end GlobalTheory.Ex.GtValues
