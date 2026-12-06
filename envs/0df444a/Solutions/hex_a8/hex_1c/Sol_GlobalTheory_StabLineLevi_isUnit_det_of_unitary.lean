-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.isUnit_det_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:17:12.730104+00:00
-- url     : https://prove2.me/submissions/1ebce30b-0436-452b-a566-b30c06cf40b5

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d k : ℕ}
variable {c}
variable {J : Matrix (Fin d) (Fin d) R} {ι : Matrix (Fin d) (Fin k) R} {π : Matrix (Fin k) (Fin d) R} {x y : Fin d → R}
variable (hD : vecMulVec x (J *ᵥ fun i => c (y i)) + ι * π - vecMulVec y (J *ᵥ fun i => c (x i)) = 1)
include hD
omit hD
theorem solution {A J₁ : Matrix (Fin k) (Fin k) R} (h : Aᵀ * J₁ * A.map c = J₁) (hJ : IsUnit J₁.det) :
    IsUnit A.det := by
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, show (A.map c).det = c A.det from (RingHom.map_det c A).symm] at h2
  have h3 : (A.det * c A.det) * J₁.det = 1 * J₁.det := by rw [one_mul]; linear_combination h2
  have h4 := hJ.mul_right_cancel h3
  exact ⟨⟨A.det, c A.det, h4, by rw [mul_comm]; exact h4⟩, rfl⟩
