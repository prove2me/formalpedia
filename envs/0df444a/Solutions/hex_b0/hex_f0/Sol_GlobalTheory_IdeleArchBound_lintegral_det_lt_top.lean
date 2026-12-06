-- Prove2me | solution 1 for GlobalTheory.IdeleArchBound.lintegral_det_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:34.532485+00:00
-- url     : https://prove2.me/submissions/cda491e8-4593-4802-b0ad-fab6c156ba80

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_97.hex_3e.Thm_GlobalTheory_IdeleArchBound_exists_det_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
open GlobalTheory GlobalTheory.IdeleArchBound
open scoped ENNReal
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.IdeleArchBound
theorem _root_.solution (L : V →L[ℝ] V →L[ℝ] V) (ν : Measure V) [ν.IsAddHaarMeasure] (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (((1 + ‖x‖) ^ (Module.finrank ℝ V * (k + 1) + 1))⁻¹ * |(L x).det| ^ k) ∂ν < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := exists_det_le L
  set n := Module.finrank ℝ V
  have hI := (integrable_one_add_norm (μ := ν) (r := (n + 1 : ℕ)) (by push_cast; linarith)).const_mul (C ^ k)
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hI.lintegral_lt_top
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1.le, Real.rpow_natCast]
  calc ((1 + ‖x‖) ^ (n * (k + 1) + 1))⁻¹ * |(L x).det| ^ k
      ≤ ((1 + ‖x‖) ^ (n * (k + 1) + 1))⁻¹ * (C * (1 + ‖x‖) ^ n) ^ k := by gcongr; exact hC x
    _ = C ^ k * ((1 + ‖x‖) ^ (n + 1))⁻¹ := by
      field_simp
      ring
end GlobalTheory.IdeleArchBound
