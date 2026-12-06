-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.transpose_mulVec_fix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:17:11.207421+00:00
-- url     : https://prove2.me/submissions/e7a74021-a880-4786-a701-20d648a5ffdb

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
theorem solution {Q : Matrix (Fin d) (Fin d) R} (hQ : Qᵀ * J * Q.map c = J) (hQx : Q *ᵥ x = x) :
    Qᵀ *ᵥ (J *ᵥ fun i => c (x i)) = J *ᵥ fun i => c (x i) := by
  have hc : Q.map c *ᵥ (fun i => c (x i)) = fun i => c (x i) := by
    ext i
    have := congrFun hQx i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
    rw [← this, map_sum]
    simp [map_mul]
  conv_lhs => rw [← hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ]
