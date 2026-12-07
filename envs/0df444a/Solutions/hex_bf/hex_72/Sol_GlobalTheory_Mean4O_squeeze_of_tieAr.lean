-- Prove2me | solution 1 for GlobalTheory.Mean4O.squeeze_of_tieAr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:54.582916+00:00
-- url     : https://prove2.me/submissions/30fc6c02-d9f4-4084-ac08-f3cacdd33f16

import Mathlib
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_51.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeightStatement
import Definitions.hex_c1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmallStatement
import Definitions.hex_39.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqueezeOfTieAr
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_bb.hex_4f.Thm_GlobalTheory_Mean4O_IsBundleModel_exists_rel
import Theorems.hex_18.hex_87.Thm_GlobalTheory_Mean4O_TieArOn_exists_rel
import Theorems.hex_23.hex_87.Thm_GlobalTheory_Mean4O_TieAr_exists_rel
import Theorems.hex_56.hex_de.Thm_GlobalTheory_T_self_intersection_lower_height
import Theorems.hex_19.hex_d5.Thm_GlobalTheory_T_self_intersection_upper_dense_small
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution : GlobalTheory.Published.VolNef → GlobalTheory.Published.VolGe → GlobalTheory.Published.ArCalc →
    ∀ (D : D7) (Y : ShimX D.what₂.Tau) (A : SlopeTestRemainingChoices Y), TieAr A → Squeeze A := by
  intro h1 h2 h3 D Y A hT L hs hn c e
  obtain ⟨m, H, hsp, hnf, n, ν, r, hn0, hν, hSI, hg, hx₁, -, hr, hd⟩ := hT.exists_rel hs hn c
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos : 0 < ν * (n : ℝ) ^ (dimY Y + 1) := by positivity
  have key : ((dimY Y : ℝ) + 1) * (n * e) * gdeg H (dimY Y) =
      ν * (n : ℝ) ^ (dimY Y + 1) * (((dimY Y : ℝ) + 1) * e * Y.geoC L c) := by
    rw [hg]; ring
  refine ⟨fun hy => ?_, fun ⟨Z, hZ, hy⟩ => ?_⟩
  · have := GlobalTheory.T.self_intersection_lower_height h1 h3 m.k m.X m.p (dimY Y) m.av H _ (n * e) hsp hnf hSI
      (fun x hx => have ⟨y, h⟩ := hx₁ x hx
        ⟨_, (hr x y h).2.2, mul_le_mul_of_nonneg_left (hy _ (hr x y h).2.1) hn'.le⟩)
    rw [key] at this
    exact le_of_mul_le_mul_left this hpos
  · have := GlobalTheory.T.self_intersection_upper_dense_small h2 h3 m.k m.X m.p (dimY Y) m.av H _ (n * e) hsp hnf hSI
      (Dense.mono (fun x hx => by
        obtain ⟨y, hyZ, h⟩ := hx
        exact ⟨(hr x y h).1, _, (hr x y h).2.2, mul_le_mul_of_nonneg_left (hy _ hyZ) hn'.le⟩) (hd Z hZ))
    rw [key] at this
    exact le_of_mul_le_mul_left this hpos
end GlobalTheory.Mean4O
