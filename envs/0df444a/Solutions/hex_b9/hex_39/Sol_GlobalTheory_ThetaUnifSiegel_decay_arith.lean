-- Prove2me | solution 1 for GlobalTheory.ThetaUnifSiegel.decay_arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:34:52.871672+00:00
-- url     : https://prove2.me/submissions/aca9d899-9eb0-42a5-863f-c5e4f8faa455

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_8d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterTrivialImpliesIntegralTrace
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartz
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeEquivarianceStatement
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBoundStatement
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_e4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodicStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_0c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinatesStatement
import Definitions.hex_79.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRationalPointsStatement
import Definitions.hex_c2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinatesStatement
import Definitions.hex_ed.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCompactBound
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay GlobalTheory.ThetaDenom
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnifSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution (Q H m C₃ C₄ C₂ B₀ : ℝ) (a ℓ : ℕ) (hm0 : 0 ≤ m) (hm : m ≤ C₄ * H) (hH : 1 ≤ H)
    (key : Q ≤ C₃ * m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) :
    Q ≤ (max C₃ 0 * (max C₄ 1 ^ a * (1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0))) * H ^ (a + 2 * ℓ) := by
  have hc : (1:ℝ) ≤ max C₂ 1 := le_max_right _ _
  have hb : (0:ℝ) ≤ max B₀ 0 := le_max_right _ _
  have hd : (1:ℝ) ≤ max C₄ 1 := le_max_right _ _
  have he : (0:ℝ) ≤ max C₃ 0 := le_max_right _ _
  have hH0 : 0 ≤ H := by linarith
  have hHp : 1 ≤ H ^ (2 * ℓ) := one_le_pow₀ hH
  have hc0 : (0:ℝ) ≤ max C₂ 1 := by linarith
  have hd0 : (0:ℝ) ≤ max C₄ 1 := by linarith
  have hY0 : 0 ≤ 1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0 :=
    add_nonneg zero_le_one (mul_nonneg (pow_nonneg (mul_nonneg hc0 hH0) _) hb)
  have hX0 : 0 ≤ m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0) := mul_nonneg (pow_nonneg hm0 _) hY0
  have h1 : Q ≤ max C₃ 0 * (m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) := by
    calc Q ≤ C₃ * m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0) := key
      _ = C₃ * (m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) := by ring
      _ ≤ max C₃ 0 * (m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
  have hmd : m ≤ max C₄ 1 * H := le_trans hm (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0)
  have h2 : m ^ a ≤ max C₄ 1 ^ a * H ^ a := by rw [← mul_pow]; exact pow_le_pow_left₀ hm0 hmd a
  have h3 : 1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0 ≤ (1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0) * H ^ (2 * ℓ) := by
    rw [mul_pow]; nlinarith [hHp]
  have h4 : m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0) ≤
      (max C₄ 1 ^ a * H ^ a) * ((1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0) * H ^ (2 * ℓ)) :=
    mul_le_mul h2 h3 hY0 (mul_nonneg (pow_nonneg hd0 _) (pow_nonneg hH0 _))
  calc Q ≤ max C₃ 0 * (m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) := h1
    _ ≤ max C₃ 0 * ((max C₄ 1 ^ a * H ^ a) * ((1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0) * H ^ (2 * ℓ))) :=
      mul_le_mul_of_nonneg_left h4 he
    _ = _ := by rw [pow_add]; ring
