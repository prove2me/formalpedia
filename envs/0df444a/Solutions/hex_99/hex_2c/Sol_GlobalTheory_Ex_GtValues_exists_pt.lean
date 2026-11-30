-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:17:02.793156+00:00
-- url     : https://prove2.me/submissions/cfa44a20-bcb2-4285-8b2a-6be53874c801

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_Ex_GtValues_exists_gt_pt
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_Ex_GtValues_theta_eq
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_Ex_GtValues_pt_iff
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_Ex_GtValues_c_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq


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
omit y
namespace GlobalTheory.Ex.GtValues
theorem _root_.solution (c : N.Gt) : ∃ g, ν.Pt g c := by
  let y : Sp F := (⊥ : PrimeSpectrum F)
  obtain ⟨g, hb, hv⟩ := exists_gt_pt (D := D) (F := F) (good ν y) (ν.eA c.b) (fun χ => toStkU y (c.s (ν.eX.symm χ)))
    (by rw [map_zero, NumD.Gt.s_zero]; exact map_one _) (fun χ χ' => by
      have e := congrArg (toStkU y) (c.mult (ν.eX.symm χ) (ν.eX.symm χ'))
      rw [map_mul, map_mul, theta_eq ν y, c_eq, c_eq, ν.eX.apply_symm_apply, ν.eX.apply_symm_apply, ← map_add] at e
      exact e)
  exact ⟨g, (pt_iff ν y _ _).2 ⟨hb.symm, fun χ => ((hv _).trans (by rw [ν.eX.symm_apply_apply])).symm⟩⟩
end GlobalTheory.Ex.GtValues
