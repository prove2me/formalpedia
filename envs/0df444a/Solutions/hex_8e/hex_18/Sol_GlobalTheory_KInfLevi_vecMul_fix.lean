-- Prove2me | solution 1 for GlobalTheory.KInfLevi.vecMul_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:50:27.9696+00:00
-- url     : https://prove2.me/submissions/42b78a8c-5f47-477f-87be-c902cc926641

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_14.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirst
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_SplitPlace_map_mulVec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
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
open GlobalTheory GlobalTheory.KInfLevi
open Matrix
variable {R : Type} [CommRing R] {d d₁ : ℕ}
namespace GlobalTheory.KInfLevi
theorem _root_.solution (c : R →+* R) {J K : Matrix (Fin d) (Fin d) R} (hK : Kᵀ * J * K.map c = J)
    {y : Fin d → R} (hy : K *ᵥ y = y) : (J *ᵥ fun i => c (y i)) ᵥ* K = J *ᵥ fun i => c (y i) := by
  have hcy : (fun i => c (y i)) = K.map c *ᵥ fun i => c (y i) := by
    funext i
    conv_lhs => rw [← hy]
    exact RingHom.map_mulVec c K y i
  rw [← mulVec_transpose]
  conv_lhs => rw [hcy]
  rw [mulVec_mulVec, mulVec_mulVec, hK]
end GlobalTheory.KInfLevi
