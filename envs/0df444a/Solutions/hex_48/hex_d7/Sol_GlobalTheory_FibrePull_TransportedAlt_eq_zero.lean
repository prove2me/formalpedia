-- Prove2me | solution 1 for GlobalTheory.FibrePull.TransportedAlt.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:29:24.002437+00:00
-- url     : https://prove2.me/submissions/134e523c-c1dc-470f-a646-5bc87f5b62b2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Type} [CommRing A] [IsLocalRing A]
variable {w : LB.Iso L' (L.pull F)} {p' : Y' ⟶ X'} {p : Y ⟶ X} {h : Y' ⟶ Y} {n : ℕ}
namespace GlobalTheory.FibrePull
namespace TransportedAlt
theorem _root_.solution (hL : L.IsLB) (hp : p' ≫ F = h ≫ p) {a : SecP L' p' n} {t : SecP L p n} (H : TransportedAlt w a t h)
    (ht : ∀ i, t.f i = 0) (i) : a.f i = 0 := by
  refine fn_ext fun y hy => ?_
  obtain ⟨j, hj⟩ := exists_chart hL (F (p' y))
  have e := H _ (𝟙 _) y (fun _ => j) i (fun _ => hj) (fun k => Set.mem_iInter.1 hy k)
  have hm : (𝟙 Y' ≫ h) y ∈ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j) := Set.mem_iInter.2 fun _ => by
    show (h ≫ p) y ∈ L.U j
    rw [← hp]; exact hj
  have z₁ : gs (𝟙 Y' ≫ h) y (LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)) (t.f fun _ => j) = 0 := by
    refine (congrArg (gs _ _ _) (ht fun _ => j)).trans ((gs_eq _ _ _ hm _).trans ?_)
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  rw [z₁] at e
  refine ((Units.mul_right_eq_zero _).1 e.symm).trans ?_
  exact ((gs_eq _ _ _ hy _).trans ((congrArg _ (map_zero _)).trans (map_zero _))).symm
end TransportedAlt
end GlobalTheory.FibrePull
