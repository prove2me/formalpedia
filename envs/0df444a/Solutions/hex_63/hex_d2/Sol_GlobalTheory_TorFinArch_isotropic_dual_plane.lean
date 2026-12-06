-- Prove2me | solution 1 for GlobalTheory.TorFinArch.isotropic_dual_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:00.338484+00:00
-- url     : https://prove2.me/submissions/26ddda15-9fc6-4ec2-adbc-5cd65fe92ca4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_1f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPos
import Theorems.hex_3d.hex_ab.Thm_GlobalTheory_TorFinArch_herm_map_eq
import Theorems.hex_31.hex_f1.Thm_GlobalTheory_TorFinArch_form_smul_right
import Theorems.hex_62.hex_db.Thm_GlobalTheory_TorFinArch_form_smul_left
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin GlobalTheory.TorFin
noncomputable section
open GlobalTheory GlobalTheory.TorFinArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TorFinArch
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), IsCMExt F E σ → ∀ (d r s : ℕ) (W : Spc F E d), W.IsSkew σ B r s → ∀ (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0), σ c = -c → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ τ : E →+* ℂ, (star (fun i => τ (H'.x i)) ᵥ* (c • W.J.map σ).map τ) ⬝ᵥ (fun i => τ (H'.x i)) = 0 ∧ (star (fun i => τ (c⁻¹ * H'.y i)) ᵥ* (c • W.J.map σ).map τ) ⬝ᵥ (fun i => τ (c⁻¹ * H'.y i)) = 0 ∧ (star (fun i => τ (H'.x i)) ᵥ* (c • W.J.map σ).map τ) ⬝ᵥ (fun i => τ (c⁻¹ * H'.y i)) = 1 := by
  intro F E _ _ _ _ _ σ B hcm d r s W _ hσ c hc _ d₁ W₁ H' i₀ i₁ hH τ
  have hτσ := hcm.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [herm_map_eq σ hτσ hσ, hH.xx, map_zero, mul_zero, map_zero]
  · rw [herm_map_eq σ hτσ hσ, form_smul_right, form_smul_left, hH.yy, mul_zero, mul_zero, map_zero, mul_zero, map_zero]
  · rw [herm_map_eq σ hτσ hσ, form_smul_right, hH.xy, mul_one, hσ, mul_inv_cancel₀ hc, map_one]
end GlobalTheory.TorFinArch
