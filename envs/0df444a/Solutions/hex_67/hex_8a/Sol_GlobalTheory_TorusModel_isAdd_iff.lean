-- Prove2me | solution 1 for GlobalTheory.TorusModel.isAdd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:05:27.318573+00:00
-- url     : https://prove2.me/submissions/470c513d-4fe0-4b8a-ad85-0e1f67b3dafc

import Mathlib
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}
namespace GlobalTheory.TorusModel
theorem _root_.solution (g g' g'' : GtPt D T) : g.IsAdd g' g'' ↔ g''.b = g.b * g'.b ∧ ∀ χ y J, Good D.P.L y J →
    cv g'' χ y J * th D y J (cP D _ χ) g.b g'.b = cv g χ y J * cv g' χ y J :=
  and_congr Iff.rfl (forall_congr' fun _ => ⟨fun h _ _ hJ =>
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_cubAtT hJ _ _ _))).symm.trans
      ((val_corr hJ h _).trans (val_mul hJ _ _ _)),
    fun h => corr_of_val D.P.isLB fun y J hJ => ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) rfl (val_cubAtT hJ _ _ _))).trans ((h y J hJ).trans (val_mul hJ _ _ _).symm)⟩)
end GlobalTheory.TorusModel
