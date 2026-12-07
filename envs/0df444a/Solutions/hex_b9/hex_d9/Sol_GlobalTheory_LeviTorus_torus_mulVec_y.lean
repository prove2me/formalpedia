-- Prove2me | solution 1 for GlobalTheory.LeviTorus.torus_mulVec_y
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:41:11.410586+00:00
-- url     : https://prove2.me/submissions/6280c60a-e087-4058-9670-c44bed06631a

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_LeviTorus_dot_yx
import Theorems.hex_83.hex_81.Thm_GlobalTheory_LeviTorus_vmv_mulVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.LeviTorus
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j)
  (hXX : X ⬝ᵥ J *ᵥ (fun i => c (X i)) = 0) (hYY : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0)
  (hXY : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
include hc hJ hXY
theorem solution (t : Rˣ) (hYY : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0) :
    torusMat c J X Y t *ᵥ Y = c (↑t⁻¹ : R) • Y := by
  have hyx := dot_yx hc hJ hXY
  simp only [torusMat, add_mulVec, one_mulVec, smul_mulVec, vmv_mulVec]
  rw [dotProduct_comm (J *ᵥ _) Y, dotProduct_comm (J *ᵥ _) Y, hyx, hYY]
  module
