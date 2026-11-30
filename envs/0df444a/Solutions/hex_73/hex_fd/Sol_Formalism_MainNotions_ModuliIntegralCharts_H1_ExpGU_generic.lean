-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU.generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:16.516346+00:00
-- url     : https://prove2.me/submissions/d6f85195-a74c-4826-8ec4-14267bcc6802

import Definitions.hex_3c.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_UnitIdSt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Theorems.hex_dc.hex_d9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_const_coeff_pair_form_zero
import Theorems.hex_d9.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_cocycle_first_face_exp
import Theorems.hex_e0.hex_1f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_cocycle_second_face_exp
import Theorems.hex_42.hex_b6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_g_ad
import Theorems.hex_0a.hex_83.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_g_hL
import Theorems.hex_42.hex_e0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac_add
import Theorems.hex_f0.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac_mul
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_30.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_sb_gen
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
open NumberField MvPowerSeries
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FB)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Type} [CommRing S] [Algebra ℚ S] {d n : ℕ} [StarRing (𝓞 E)] (B : FB S d (𝓞 E)) {h : PS S 2 d}
  (hg : B.IsCanonGauge S h)
include hg
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
theorem _root_.solution (w a : 𝓞 E) :
    FB.expS S (-sb ![AQ B.A (1 + a * star a)] (B.hL S h w)) * E2 (B.ad (star a)) (AQ B.A a) (AQ B.A w) =
      E3 B.ph1 (AQ B.A 1) (AQ B.A (a * star a)) (AQ B.A ((1 + a * star a) * w)) *
        E3 B.ph2 (AQ B.A 1) (AQ B.A w) (AQ B.A (a * star a * w)) *
        E3 B.ph2 (AQ B.A (a * star a)) (AQ B.A w) (AQ B.A (a * star a * w)) * E2 (B.ad a) (AQ B.A 1) (AQ B.A (a * w)) *
        FB.expS S (-sb ![AQ B.A a] (B.hL S h w)) ^ 2 * FB.expS S (-sb ![AQ B.A 1] (B.hL S h w)) *
        FB.expS S (-sb ![AQ B.A (a * star a)] (B.hL S h w)) := by
  have g : ∀ c, ac (AQ B.A c) (gen 0 : Q S d 1) = AQ B.A c := fun c => Subtype.ext (funext fun i =>
    (congrArg (sb · (B.A.act c i)) (funext fun j => by fin_cases j; rfl)).trans (sb_gen _))
  have m : ∀ c c', ac (AQ B.A c) (AQ B.A c') = AQ B.A (c * c') := fun c c' => by rw [← g c', ← ac_mul, g]
  have p : ∀ c c', op (FQ B.G) (AQ B.A c) (AQ B.A c') = AQ B.A (c + c') := fun c c' => by rw [← g c, ← g c', ← ac_add, g]
  have cc := fun u v : Q S d 1 => const_coeff_pair_form_zero B hg u v
  simp only [cocycle_first_face_exp B hg, cocycle_second_face_exp B hg, g_ad B hg, g_hL, m, p, star_star, pow_two]
  repeat rw [← TB.WickVanishing.gt_expS_add _ _ (by simp [cc]) (by simp [cc])]
  congr 1
  ring_nf
end Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
