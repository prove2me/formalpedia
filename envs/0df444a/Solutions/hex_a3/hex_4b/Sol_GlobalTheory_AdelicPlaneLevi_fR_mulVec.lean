-- Prove2me | solution 1 for GlobalTheory.AdelicPlaneLevi.fR_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:11:22.066348+00:00
-- url     : https://prove2.me/submissions/4917add1-1499-44bb-be80-b3cd954d2a58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem solution (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    fR c J (A *ᵥ u) (A *ᵥ v) = u ⬝ᵥ (Aᵀ * J * A.map c) *ᵥ (fun i => c (v i)) := by
  unfold fR
  have hcv : (fun i => c ((A *ᵥ v) i)) = A.map c *ᵥ (fun i => c (v i)) := by
    ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hcv, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]
