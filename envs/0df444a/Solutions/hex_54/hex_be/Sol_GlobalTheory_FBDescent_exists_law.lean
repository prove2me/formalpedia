-- Prove2me | solution 1 for GlobalTheory.FBDescent.exists_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:44:10.463157+00:00
-- url     : https://prove2.me/submissions/188e7d01-3bf8-4e19-a6d3-70f2a901a150

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Theorems.hex_b2.hex_b1.Thm_GlobalTheory_FBDescent_nc_of_map
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
namespace GlobalTheory.FBDescent
theorem _root_.solution (hf : Function.Injective f) (G : FGLaw k d) (F : Pt R 2 d) (hF : G.F = mapPt f F) :
    ∃ G' : FGLaw R d, G'.F = F := by
  have c : NoConst F := nc_of_map hf (hF ▸ nc_law G)
  refine ⟨⟨F, c, fun i => ?_, fun i => ?_, fun i => ?_⟩, rfl⟩
  · have h := G.unit i
    rw [hF] at h
    apply map_inj hf
    rw [map_X]
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  · have h := G.comm i
    rw [hF] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  · have h := G.assoc i
    rw [hF] at h
    change ev (n := 3) ![addOf F (pt R d 0) (pt R d 1), pt R d 2] (F i) =
        ev (n := 3) ![pt R d 0, addOf F (pt R d 1) (pt R d 2)] (F i)
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
end GlobalTheory.FBDescent
