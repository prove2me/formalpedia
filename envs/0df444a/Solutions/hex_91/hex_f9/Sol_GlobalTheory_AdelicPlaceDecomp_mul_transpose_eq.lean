-- Prove2me | solution 1 for GlobalTheory.AdelicPlaceDecomp.mul_transpose_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:57.223267+00:00
-- url     : https://prove2.me/submissions/63bdf086-ffaf-4d3b-a881-6f1f2901ff67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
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
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaceDecomp
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicPlaceDecomp
theorem _root_.solution {n d : ℕ} {e s : AF F} (hs : s * e = e) {δ : Matrix (Fin n) (Fin d) (AE F E)}
    (hδ : e • δ = δ) {K H : Matrix (Fin d) (Fin d) (AE F E)} (hK : K - 1 = s • (H - 1)) : δ * Kᵀ = δ * Hᵀ := by
  have hK' : K = s • (H - 1) + 1 := sub_eq_iff_eq_add.1 hK
  have hY : e • (δ * (H - 1)ᵀ) = δ * (H - 1)ᵀ := by rw [← Matrix.smul_mul, hδ]
  have h2 : s • (δ * (H - 1)ᵀ) = δ * (H - 1)ᵀ := by rw [← hY, smul_smul, hs]
  calc δ * Kᵀ = s • (δ * (H - 1)ᵀ) + δ := by
        rw [hK', transpose_add, transpose_smul, transpose_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = δ * (H - 1)ᵀ + δ := by rw [h2]
    _ = δ * Hᵀ := by rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
end GlobalTheory.AdelicPlaceDecomp
