-- Prove2me | solution 1 for GlobalTheory.FibreCoinv.integral_omB_translate_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:06.716011+00:00
-- url     : https://prove2.me/submissions/340a8d57-c392-423c-b2a7-5411a0a064af

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryActionStatement
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableZetaIntegralMatrixSchwartz
import Definitions.hex_c9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarGlHaarIntegral
import Theorems.hex_2b.hex_b7.Thm_GlobalTheory_FibreCoinv_integrable_omB
import Theorems.hex_83.hex_a6.Thm_GlobalTheory_FibreCoinv_omB_sub_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4d.hex_b9.Thm_GlobalTheory_SplitFlip_omB_mul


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
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
open GlobalTheory GlobalTheory.FibreCoinv
open GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.FibreCoinv
theorem _root_.solution {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (ν α : kˣ →* ℂˣ) (hν : GlobalTheory.KSplit.IsSmU ν) (hd : (n : ℝ) - 1 < (Fintype.card D : ℝ) / 2)
    {Y : Matrix (Fin n) D k} {Z : Matrix D (Fin n) k} (hZ : Y * Z = 1) {Ψ : Matrix (Fin n) D k → ℂ}
    (hΨ : Ψ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) D k)) (μ : Measure (GL (Fin n) k)) [μ.IsHaarMeasure]
    (g₀ : GL (Fin n) k) :
    ∫ h, omB ν α h 1 (omB ν α g₀ 1 Ψ - Ψ) Y ∂μ = 0 := by
  have e : ∀ h : GL (Fin n) k, omB ν α h 1 (omB ν α g₀ 1 Ψ - Ψ) Y =
      omB ν α (h * g₀) 1 Ψ Y - omB ν α h 1 Ψ Y := fun h => by
    rw [omB_sub_apply]
    have := omB_mul ν α h g₀ (1 : GL D k) 1 Ψ
    rw [one_mul] at this
    rw [this]
  simp_rw [e]
  have hi := integrable_omB ν α hν hd hZ hΨ μ
  rw [integral_sub (hi.comp_mul_right g₀) hi, integral_mul_right_eq_self (fun h => omB ν α h 1 Ψ Y) g₀, sub_self]
end GlobalTheory.FibreCoinv
