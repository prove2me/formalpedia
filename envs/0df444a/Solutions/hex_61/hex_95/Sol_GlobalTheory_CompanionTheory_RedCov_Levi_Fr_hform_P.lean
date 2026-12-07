-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.hform_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:09.026782+00:00
-- url     : https://prove2.me/submissions/c689a38a-796b-42fb-8252-fe15af4716c3

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_74.hex_3d.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_hform_eq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_91.hex_eb.Thm_GlobalTheory_Mem_ClassFinite_hform_eq
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_Member_RatElt_hform_eq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {n m : ℕ}
variable {s : K →+* K} {J : Matrix (Fin n) (Fin n) K} {J' : Matrix (Fin m) (Fin m) K}
  {P : Matrix (Fin n) (Fin m) K} {Q : Matrix (Fin m) (Fin n) K} {x y : Matrix (Fin n) (Fin 1) K}
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (h : Fr s J J' P Q x y) (z : Fin m → K) :
    Formalism.UG.hform s J (P *ᵥ z) (P *ᵥ z) = Formalism.UG.hform s J' z z := by
  have e : (fun i => s ((P *ᵥ z) i)) = P.map s *ᵥ (fun i => s (z i)) := funext fun i => RingHom.map_mulVec s P z i
  have e2 : J' *ᵥ z = cT s P *ᵥ ((J * P) *ᵥ z) := by rw [Matrix.mulVec_mulVec, ← h.gram, Matrix.mul_assoc]
  rw [hform_eq, hform_eq, e, Matrix.mulVec_mulVec, e2, Matrix.dotProduct_mulVec (fun i => s (z i))]
  change _ = ((fun i => s (z i)) ᵥ* (P.map s)ᵀ) ⬝ᵥ _
  rw [Matrix.vecMul_transpose]
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
