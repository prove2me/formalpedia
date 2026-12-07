-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.StabDec.isUnit_det_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:36.540029+00:00
-- url     : https://prove2.me/submissions/5516858e-9ddf-462e-9743-e9b9f7830fc2

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVector
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.StabDec
open Matrix GlobalTheory.LeviElem
variable {R : Type} [CommRing R]
namespace GlobalTheory.ThK.LemF.StabDec
theorem _root_.solution {b : ℕ} (s : R →+* R) (J₁ β : Matrix (Fin b) (Fin b) R) (hJ : IsUnit J₁.det)
    (hβ : βᵀ * J₁ * β.map s = J₁) : IsUnit β.det := by
  have h := congrArg Matrix.det hβ
  rw [det_mul, det_mul, det_transpose] at h
  rw [← h] at hJ
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hJ)
end GlobalTheory.ThK.LemF.StabDec
