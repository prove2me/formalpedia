-- Prove2me | solution 1 for GlobalTheory.LeviHC.exists_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:59.293402+00:00
-- url     : https://prove2.me/submissions/05d5a62c-7ce9-4308-957a-08cd1427092d

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Theorems.hex_d4.hex_de.Thm_GlobalTheory_LeviHC_exists_isLineOf
import Theorems.hex_37.hex_c8.Thm_GlobalTheory_LeviHC_conjTranspose_map
import Theorems.hex_2e.hex_5c.Thm_GlobalTheory_LeviHC_isUnit_det_map
import Theorems.hex_f2.hex_c1.Thm_GlobalTheory_LeviHC_skew_parts
import Theorems.hex_d1.hex_d0.Thm_Formalism_DivisionValues_R0_conjTranspose_map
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
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviHC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {w : InfinitePlace F} {τ : EmbOver E w} {Z : Matrix (Fin n) (Fin n) ℂ} {γ : ℝ → GAd σ J}
namespace GlobalTheory.LeviHC
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : EmbOver E w) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃ γ₁ γ₂, IsLineOf σ J τ ((1 / 2 : ℂ) • (X - adj (J.map τ.1) X)) γ₁ ∧
      IsLineOf σ J τ ((-Complex.I / 2 : ℂ) • (X + adj (J.map τ.1) X)) γ₂ ∧
      X = (1 / 2 : ℂ) • (X - adj (J.map τ.1) X) + Complex.I • ((-Complex.I / 2 : ℂ) • (X + adj (J.map τ.1) X)) := by
  obtain ⟨s1, s2, s3⟩ := skew_parts (conjTranspose_map h hJ τ.1) (isUnit_det_map hJ τ.1) X
  obtain ⟨γ₁, h1⟩ := exists_isLineOf (τ := τ) h hJ s1
  obtain ⟨γ₂, h2⟩ := exists_isLineOf (τ := τ) h hJ s2
  exact ⟨γ₁, γ₂, h1, h2, s3⟩
end GlobalTheory.LeviHC
