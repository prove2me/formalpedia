-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.rig_fib_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:43.960773+00:00
-- url     : https://prove2.me/submissions/ac4c7472-04e5-4fd0-94ac-14226932e013

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_8f.hex_07.Thm_GlobalTheory_ArcPts_Transfer_rig_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff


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
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f) {R : Type} [CommRing R] (y' : Sp R ⟶ S')
variable [IsLocalRing R] {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : IsRigIso m.cm t'.PP t.PP w)
    {x' : Sp R ⟶ t'.G.left} {x : Sp R ⟶ t.G.left} (hx : x' ≫ m.φ = x) (h₀ : x' = y' ≫ eSec t'.G)
    {τ : t.PP.L.ι → R} {τ' : t'.PP.L.ι → R} (hτ : FrmRel w x' τ τ') :
    (∀ k, ⊤ ≤ x' ⁻¹ᵁ t'.PP.L.U k →
      τ' k = valR y' ((t'.PP.L.pull (eSec t'.G)).U (fun _ => k)) (t'.PP.rig.s (fun _ => k)).val) ↔
    ∀ j, ⊤ ≤ x ⁻¹ᵁ t.PP.L.U j →
      τ j = valR (y' ≫ f) ((t.PP.L.pull (eSec t.G)).U (fun _ => j)) (t.PP.rig.s (fun _ => j)).val := by
  subst hx
  have P := (maps_iff w _ (fun _ => eSec t.G) _ t'.PP.rig t.PP.rig m.cm.e _
    (rigPull_le m.cm.F m.cm.e m.cm.e_comm t.PP.L) (fun _ => rfl)).1 hw.2
  have e := m.cm.e_comm
  rw [m.base] at P e
  exact rig_iff t.PP.isLB t'.PP.isLB e P h₀ hτ
end GlobalTheory.ArcPts.Transfer
