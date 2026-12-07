-- Prove2me | solution 1 for GlobalTheory.UnipSpNorm.perp_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:48.999358+00:00
-- url     : https://prove2.me/submissions/d267b291-99e8-4d15-9021-6e536b801015

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitUnipotent
import Theorems.hex_39.hex_1f.Thm_GlobalTheory_UnipSpNorm_mat_mul_inv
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.UnipSpNorm
open GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnipSpNorm
theorem _root_.solution {d j : ℕ} {J : Matrix (Fin d) (Fin d) E} (Y : Matrix (Fin d) (Fin j) E) (h : UA σ J)
    (C : Matrix (Fin j) (Fin j) (AE F E)) (hC : mat h⁻¹ * incM F Y = incM F Y * C) (v : Fin d → AE F E)
    (hv : v ᵥ* (incM F J * (incM F Y).map (cA σ)) = 0) :
    (mat h *ᵥ v) ᵥ* (incM F J * (incM F Y).map (cA σ)) = 0 := by
  have hiso : (mat h)ᵀ * incM F J * (mat h).map (cA σ) = incM F J := h.2
  have hmap : ∀ M N : Matrix (Fin d) (Fin d) (AE F E), (M * N).map (cA σ) = M.map (cA σ) * N.map (cA σ) :=
    fun M N => Matrix.map_mul (f := (cA σ).toRingHom)
  have hmap' : ((mat h⁻¹) * incM F Y).map (cA σ) = (mat h⁻¹).map (cA σ) * (incM F Y).map (cA σ) :=
    Matrix.map_mul (f := (cA σ).toRingHom)
  have hmap'' : (incM F Y * C).map (cA σ) = (incM F Y).map (cA σ) * C.map (cA σ) :=
    Matrix.map_mul (f := (cA σ).toRingHom)
  have h1 : (mat h).map (cA σ) * (mat h⁻¹).map (cA σ) = 1 := by
    rw [← hmap, mat_mul_inv]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have h2 : (mat h)ᵀ * incM F J = incM F J * (mat h⁻¹).map (cA σ) := by
    calc (mat h)ᵀ * incM F J = (mat h)ᵀ * incM F J * ((mat h).map (cA σ) * (mat h⁻¹).map (cA σ)) := by
          rw [h1, Matrix.mul_one]
      _ = incM F J * (mat h⁻¹).map (cA σ) := by rw [← Matrix.mul_assoc, hiso]
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← hmap', hC,
    hmap'', ← Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
end GlobalTheory.UnipSpNorm
