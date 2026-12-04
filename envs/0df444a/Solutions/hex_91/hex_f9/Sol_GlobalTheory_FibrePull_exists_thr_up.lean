-- Prove2me | solution 1 for GlobalTheory.FibrePull.exists_thr_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:01.683374+00:00
-- url     : https://prove2.me/submissions/36d1202a-6423-4f7d-adcb-2b115ff5a8b4

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConstFam_exists_sec_up
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Type} [CommRing A] [IsLocalRing A]
variable {w : LB.Iso L' (L.pull F)} {p' : Y' ⟶ X'} {p : Y ⟶ X} {h : Y' ⟶ Y} {n : ℕ}
namespace GlobalTheory.FibrePull
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) [IsIso h] (hp : p' ≫ F = h ≫ p)
    (a : SecP L' p' n) : ∃ t : SecP L p n, TransportedAlt w a t h := by
  obtain ⟨t₀, h₀⟩ := ConstFam.exists_sec_up ((isGen_iff w).1 hw) hL hL' a
  obtain rfl : p = inv h ≫ p' ≫ F := by rw [hp, IsIso.inv_hom_id_assoc]
  refine ⟨DVR.pullSec L (fun _ => p' ≫ F) _ t₀ (inv h), fun Z r z P Q hP hQ => ?_⟩
  have e : (r ≫ h) ≫ inv h = r := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hm : (r ≫ h) z ∈ LB.wchart L (fun _ : Fin 1 => inv h ≫ p' ≫ F) P := Set.mem_iInter.2 fun k => by
    show ((r ≫ h) ≫ inv h ≫ p' ≫ F) z ∈ L.U (P k)
    rw [← Category.assoc, e]; exact hP k
  refine ((gs_res (r ≫ h) z _ hm _).trans
    (gs_pull (r ≫ h) (inv h) z _ (Out.wchart_comp_le L (fun _ => p' ≫ F) (inv h) P hm) _)).trans ?_
  rw [e]
  exact h₀ Z r z P Q (Set.mem_iInter.2 hP) (Set.mem_iInter.2 hQ)
end GlobalTheory.FibrePull
