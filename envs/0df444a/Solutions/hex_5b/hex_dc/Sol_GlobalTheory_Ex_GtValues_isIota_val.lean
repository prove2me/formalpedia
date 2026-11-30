-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.isIota_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:21.970448+00:00
-- url     : https://prove2.me/submissions/c0fc3bb7-48ab-4a9b-99c1-1509d22fa448

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_a5.hex_e8.Thm_GlobalTheory_Ex_GtValues_isIota_pt
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_Ex_GtValues_toStkU_bijective
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_4b.hex_db.Thm_GlobalTheory_Ex_GtValues_tau_eq
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_Ex_GtValues_pt_iff
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_Ex_GtValues_c_eq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d3.hex_8a.Thm_GlobalTheory_ToricData_isIota_pt
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution {z : N.X} {g : GtPtF D F} {c : N.Gt} (h : ν.Pt g c) : GtPtF.IsIota (ν.eX z) g ↔ c = N.io z := by
  let y : Sp F := (⊥ : PrimeSpectrum F)
  obtain ⟨a, b⟩ := (pt_iff ν y _ _).1 h
  rw [isIota_pt (good ν y), NumD.Gt.ext_iff, funext_iff, ν.eX.surjective.forall]
  refine and_congr ?_ (forall_congr' fun χ => ?_)
  · rw [← a, ← c_eq]; exact ν.eA.injective.eq_iff
  · exact (Eq.congr (b χ).symm (tau_eq ν y z χ).symm).trans (toStkU_bijective y).1.eq_iff
end GlobalTheory.Ex.GtValues
