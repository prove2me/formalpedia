-- Prove2me | solution 1 for GlobalTheory.VB.IsProjCurve.isMaxSubDeg_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:12:42.614902+00:00
-- url     : https://prove2.me/submissions/d6e1c5d0-85b5-4d98-9457-04ee891446e8

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_83.hex_6b.Thm_GlobalTheory_VB_isCohSub_id
import Theorems.hex_bd.hex_e5.Thm_GlobalTheory_VB_genRank_le_of_mono
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_23.hex_2a.Thm_GlobalTheory_VB_IsTorsionFree_isZero
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_VB_deg_eq_zero_of_isZero
import Theorems.hex_60.hex_3d.Thm_GlobalTheory_VB_IsProjCurve_deg_le_of_genRank_eq
import Theorems.hex_9f.hex_94.Thm_GlobalTheory_VB_IsCohSub_deg_mem
import Theorems.hex_6d.hex_c8.Thm_GlobalTheory_VB_zero_mem_subDegs
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
variable (k : Type) [Field k] [Algebra k Γ(X, ⊤)]
variable [IsIntegral X]
variable {k}
variable {L M N : LB X}
namespace GlobalTheory.VB
namespace IsProjCurve
theorem _root_.solution (hC : IsProjCurve k X) (h : IsVB F 1) :
    IsMaxSubDeg k F (max (deg k F) 0) := by
  have := h.isFiniteQC
  constructor
  · rcases max_choice (deg k F) 0 with e | e <;> rw [e]
    exacts [isCohSub_id.deg_mem, zero_mem_subDegs k F]
  · rintro _ ⟨G, i, hi, rfl⟩
    have := hi.mono
    have := hi.isFiniteQC
    have hr := genRank_le_of_mono i
    rw [h.genRank_eq] at hr
    by_cases h0 : genRank G = 0
    · rw [deg_eq_zero_of_isZero k ((h.isTorsionFree.of_mono i).isZero h0)]
      exact le_max_right _ _
    · exact (hC.deg_le_of_genRank_eq i (by rw [h.genRank_eq]; omega)).trans (le_max_left _ _)
end IsProjCurve
end GlobalTheory.VB
