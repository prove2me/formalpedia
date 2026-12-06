-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.reg_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:57:47.556484+00:00
-- url     : https://prove2.me/submissions/5ba50426-4cd6-465f-9172-6ecfd2407113

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_64.hex_89.Thm_GlobalTheory_AdelicU_absFin_tmul_le
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
import Theorems.hex_69.hex_32.Thm_GlobalTheory_ThK_Dbl_An_reg_of_bound
import Theorems.hex_2c.hex_cc.Thm_GlobalTheory_ThK_Dbl_An_unif_bound
import Theorems.hex_17.hex_45.Thm_GlobalTheory_ThK_Dbl_modFun_spec
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_ThK_Dbl_one_le_height_GL2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem solution {s₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 s₀) {H : ℂ → modFun σ Y}
    (h : ∀ μ, IsGrowForm μ → DifferentiableOn ℂ (fun s => μ (H s)) U) :
    An.Reg (fun x : G2 σ Y => (ht2 x : ℝ)) (fun s => (H s).1) s₀ := by
  obtain ⟨D, hD, hU', cD⟩ := local_compact_nhds hU
  refine An.reg_of_bound (NNReal.continuous_coe.comp ((GlobalTheory.Grow.continuous_heightGL F).comp continuous_subtype_val)) hD
    (fun x => (h ((LinearMap.proj x).comp (modFun σ Y).subtype) fun N => ⟨_, fun f hf => hf x⟩).mono hU')
    (fun s _ => (modFun_spec (H s).2).1) (An.unif_bound one_le_height_GL2 (fun f hf => (modFun_spec hf).2) fun μ hμ => ?_)
  exact cD.exists_bound_of_continuousOn ((h μ hμ).mono hU').continuousOn
