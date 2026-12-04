-- Prove2me | solution 1 for GlobalTheory.FBDescent.exists_fb_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:28:49.45213+00:00
-- url     : https://prove2.me/submissions/2f6eac0f-6739-4353-beab-ddade21c2ef2

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Theorems.hex_12.hex_40.Thm_GlobalTheory_FBDescent_exists_fb
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_FBDescent_map_tower
import Theorems.hex_09.hex_13.Thm_GlobalTheory_FBDescent_gauge_iff
import Theorems.hex_5d.hex_91.Thm_GlobalTheory_GaugeBaseChange_isCanonGauge_map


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
theorem _root_.solution [StarRing O] [Algebra R k] [Algebra ℚ k] (hf : Function.Injective (algebraMap R k))
    (B : FB k d O) (h0 : PS k 2 d) (H0 : B.IsCanonGauge k h0)
    (G : Pt R 2 d) (act : O → Pt R 1 d) (ph1 ph2 : PS R 3 d) (sy : PS R 2 d) (ad : O → PS R 2 d)
    (hF : ∀ j, B.G.F j = MvPowerSeries.map (algebraMap R k) (G j))
    (hA : ∀ a j, B.A.act a j = MvPowerSeries.map (algebraMap R k) (act a j))
    (h1 : B.ph1 = MvPowerSeries.map (algebraMap R k) ph1) (h2 : B.ph2 = MvPowerSeries.map (algebraMap R k) ph2)
    (hs : B.sy = MvPowerSeries.map (algebraMap R k) sy)
    (ha : ∀ a, B.ad a = MvPowerSeries.map (algebraMap R k) (ad a)) :
    ∃ B' : FB R d O, B'.G.F = G ∧ B'.A.act = act ∧ B'.ph1 = ph1 ∧ B'.ph2 = ph2 ∧ B'.sy = sy ∧ B'.ad = ad ∧
      ∀ (F : Type) [CommRing F] [Algebra ℚ F] [Algebra k F] [Algebra R F] [IsScalarTower R k F],
        B'.FK F = B.FK F ∧ (∀ a, B'.actK F a = B.actK F a) ∧
        (∀ h, B'.IsCanonGauge F h ↔ B.IsCanonGauge F h) ∧
        B.IsCanonGauge F (MvPowerSeries.map (algebraMap k F) h0) := by
  obtain ⟨B', rfl, rfl, rfl, rfl, rfl, rfl⟩ := exists_fb hf B G act ph1 ph2 sy ad hF hA h1 h2 hs ha
  refine ⟨B', rfl, rfl, rfl, rfl, rfl, rfl, fun F _ _ _ _ _ => ?_⟩
  have eF : B'.FK F = B.FK F := by
    funext i
    change MvPowerSeries.map _ (B'.G.F i) = MvPowerSeries.map _ (B.G.F i)
    rw [hF, ← map_tower]
  have eA : ∀ a, B'.actK F a = B.actK F a := by
    intro a
    funext i
    change MvPowerSeries.map _ (B'.A.act a i) = MvPowerSeries.map _ (B.A.act a i)
    rw [hA, ← map_tower]
  refine ⟨eF, eA, gauge_iff B' B F eF eA ?_ ?_ ?_ (fun a => ?_), ?_⟩
  · rw [h1]; exact map_tower _
  · rw [h2]; exact map_tower _
  · rw [hs]; exact map_tower _
  · rw [ha]; exact map_tower _
  · exact GaugeBaseChange.isCanonGauge_map B (Algebra.ofId k F) H0
end GlobalTheory.FBDescent
