-- Prove2me | solution 1 for GlobalTheory.IndLine.LeviK.proj_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:53.874639+00:00
-- url     : https://prove2.me/submissions/36d772dc-4ea4-4325-bb95-09a81474620c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LeviK
variable {K : Type} [Field K] (c : K →+* K) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) K) (J₁ : Matrix (Fin d₁) (Fin d₁) K)
  (ι : Matrix (Fin d) (Fin d₁) K)
variable {c J J₁ ι}
namespace GlobalTheory.IndLine.LeviK
theorem _root_.solution (hd : J₁.det ≠ 0) : J * ι.map c = (proj c J J₁ ι)ᵀ * J₁ := by
  rw [proj, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]
end GlobalTheory.IndLine.LeviK
