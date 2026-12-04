-- Prove2me | solution 1 for GlobalTheory.FBDescent.exists_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:07:45.675371+00:00
-- url     : https://prove2.me/submissions/7a2906d7-f2d0-46a1-928a-e2f13acfa04e

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Theorems.hex_ad.hex_91.Thm_GlobalTheory_FBDescent_mapPt_inj
import Theorems.hex_b2.hex_b1.Thm_GlobalTheory_FBDescent_nc_of_map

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
variable {O : Type} [CommRing O]
namespace GlobalTheory.FBDescent
theorem _root_.solution (hf : Function.Injective f) {G : FGLaw k d} (A : OAct O G) (G' : FGLaw R d)
    (hF : G.F = mapPt f G'.F) (act : O → Pt R 1 d) (hA : ∀ a, A.act a = mapPt f (act a)) :
    ∃ A' : OAct O G', A'.act = act := by
  have c : ∀ a, NoConst (act a) := fun a => nc_of_map hf (hA a ▸ nc_act A a)
  refine ⟨⟨act, c, fun a => ?_, fun a b => ?_, fun a b => ?_, ?_⟩, rfl⟩
  · have h := A.hom a
    have ca := c a
    simp only [FGLaw.add, hF, hA] at h
    apply mapPt_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  · have h := A.add_act a b
    have ca := c a
    have cb := c b
    simp only [FGLaw.add, hF, hA] at h
    apply mapPt_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  · have h := A.mul_act a b
    have ca := c a
    have cb := c b
    simp only [hA] at h
    apply mapPt_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  · have h := A.one_act
    simp only [hA] at h
    apply mapPt_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
end GlobalTheory.FBDescent
