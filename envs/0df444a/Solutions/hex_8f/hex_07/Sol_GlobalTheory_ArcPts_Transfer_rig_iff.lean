-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.rig_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:53:15.300618+00:00
-- url     : https://prove2.me/submissions/93222456-9856-428c-8979-2c0f5d3e956c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_64.hex_26.Thm_GlobalTheory_ArcPts_Transfer_toStkA_wv
import Theorems.hex_62.hex_43.Thm_GlobalTheory_ArcPts_Transfer_agree_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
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
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {e' : Y' ⟶ X'} {e : Y ⟶ X} {g : Y' ⟶ Y} (hψ : e' ≫ F = g ≫ e)
    {a : LB.Gen (L'.pull e')} {t : LB.Gen (L.pull e)}
    (H : PMaps w (K := PUnit) (fun _ => e') (fun _ => e) (fun _ => 1) a t g) {y : Sp R ⟶ Y'} (hx : x = y ≫ e')
    {τ : L.ι → R} {τ' : L'.ι → R} (hτ : FrmRel w x τ τ') :
    (∀ k, ⊤ ≤ x ⁻¹ᵁ L'.U k → τ' k = valR y ((L'.pull e').U (fun _ => k)) (a.s (fun _ => k)).val) ↔
      ∀ j, ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j → τ j = valR (y ≫ g) ((L.pull e).U (fun _ => j)) (t.s (fun _ => j)).val := by
  subst hx
  have e₀ : (y ≫ g) ≫ e = (y ≫ e') ≫ F := by rw [Category.assoc, Category.assoc, hψ]
  have := agree_iff hL hL' (n := 1) (r := 1)
    (a := fun j => valR (y ≫ g) ((L.pull e).U (fun _ => j)) (t.s (fun _ => j)).val)
    (a' := fun k => valR y ((L'.pull e').U (fun _ => k)) (a.s (fun _ => k)).val) hτ fun j k hj hk => by
      apply toStkA_injective
      have hj' : ⊤ ≤ (y ≫ g) ⁻¹ᵁ (L.pull e).U (fun _ => j) :=
        (top_le_iff_cpt _ _).2 (mem_pull.2 (by
          show ((y ≫ g) ≫ e) (cpt R) ∈ L.U j
          rw [e₀]; exact hj))
      have hk' : ⊤ ≤ y ⁻¹ᵁ (L'.pull e').U (fun _ => k) := (top_le_iff_cpt _ _).2 (mem_pull.2 hk)
      rw [pow_one, map_mul, toStkA_wv hj hk]
      refine (toStkA_valR _ _ _ hj' _).trans ((congrArg Units.val
        (H _ y (cpt R) (fun _ => j) (fun _ => k) (fun _ => hj) (fun _ => hk))).trans ((Units.val_mul _ _).trans
        (congrArg₂ (· * ·) ?_ (toStkA_valR _ _ _ hk' _).symm)))
      rw [Fintype.prod_unique, zpow_one]
  simpa only [pow_one, one_mul, eq_comm] using this
end GlobalTheory.ArcPts.Transfer
