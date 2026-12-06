-- Prove2me | solution 1 for GlobalTheory.LeviTorusExists.sesq_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:50.657165+00:00
-- url     : https://prove2.me/submissions/b0910504-6a54-43f2-9d57-d12d2edfa830

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviTorusExists
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
variable {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}
namespace GlobalTheory.LeviTorusExists
theorem _root_.solution (A : Matrix (Fin d) (Fin d) R) (v w : Fin d → R) :
    sesq c j (A *ᵥ v) (A *ᵥ w) = v ⬝ᵥ (Aᵀ * j * A.map c) *ᵥ fun i => c (w i) := by
  have : (fun i => c ((A *ᵥ w) i)) = A.map c *ᵥ fun i => c (w i) := by
    ext i; exact RingHom.map_mulVec c A w i
  rw [sesq, this, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm (A *ᵥ v), dotProduct_mulVec,
    dotProduct_comm]
end GlobalTheory.LeviTorusExists
