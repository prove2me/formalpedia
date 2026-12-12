-- Prove2me | solution 1 for GlobalTheory.DecompFixed.prod_orbit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:10.112341+00:00
-- url     : https://prove2.me/submissions/0670f28e-815a-4792-9fc1-4529b25b4b62

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_2f.hex_2e.Thm_GlobalTheory_DecompFixed_image_smul_orbit
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing Polynomial
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]
namespace GlobalTheory.DecompFixed
theorem _root_.solution {α : Type} [MulAction G α] [Fintype G] [DecidableEq α] (w : α)
    (φ : α → B) (hφ : ∀ (g : G) z, φ (g • z) = g • φ z) (g : G) :
    g • (∏ z ∈ Finset.univ.image (fun h : G => h • w), (X - C (φ z))) =
      ∏ z ∈ Finset.univ.image (fun h : G => h • w), (X - C (φ z)) := by
  rw [Finset.smul_prod']
  simp_rw [smul_sub, smul_X, smul_C, ← hφ]
  conv_rhs => rw [← image_smul_orbit w g]
  rw [Finset.prod_image (fun a _ b _ h => MulAction.injective g h)]
end GlobalTheory.DecompFixed
