-- Prove2me | solution 1 for GlobalTheory.MixedLagrOrth.symp_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:32.363764+00:00
-- url     : https://prove2.me/submissions/496ceb18-f2e6-4545-9383-24c376dd36d7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedLagrangianOrthogonalDescent
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_MixedLagrGram_hTens_eq_trace
import Theorems.hex_3b.hex_57.Thm_GlobalTheory_MixedLagrXW_hTens_sandwich
import Theorems.hex_66.hex_32.Thm_GlobalTheory_MixedLagrX_incM_gram
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory GlobalTheory.MixedLagrOrth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.MixedLagrX GlobalTheory.MixedLagrXW
namespace GlobalTheory.MixedLagrOrth
theorem _root_.solution {B : Base F E} {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
    {i₀ i₁ : ℕ} (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (z z' : Matrix (Fin n) (Fin d₁) (AE F E)) :
    sy σ X W (incM F (1 : Matrix (Fin n) (Fin n) E) * z * (incM F H'.ι)ᵀ)
      (incM F (1 : Matrix (Fin n) (Fin n) E) * z' * (incM F H'.ι)ᵀ) = sy σ X W₁ z z' := by
  have g1 : (1 : Matrix (Fin n) (Fin n) E)ᵀ * X.J * (1 : Matrix (Fin n) (Fin n) E).map σ = X.J := by
    rw [Matrix.transpose_one, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.one_mul, Matrix.mul_one]
  rw [sy, sy, symp, symp, hTens_sandwich, incM_gram, incM_gram, g1, hH'.gram, GlobalTheory.MixedLagrGram.hTens_eq_trace]
end GlobalTheory.MixedLagrOrth
