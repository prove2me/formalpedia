-- Prove2me | solution 2 for GlobalTheory.ThKTermX.swap_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:38:52.930828+00:00
-- url     : https://prove2.me/submissions/21a93ea1-9418-45ae-8461-672d3a8f383b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
import Definitions.hex_2e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentNinthStatement
import Definitions.hex_65.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenthStatement
import Definitions.hex_9f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSecond
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measUA
attribute [local instance] borelUAX
noncomputable section
open GlobalTheory GlobalTheory.ThKTermX
theorem _root_.solution {ι G : Type*} [Countable ι] [MeasurableSpace G] (μ : Measure G) (s : Set G) (hs : μ s ≠ ⊤)
    (f : ι → G → ℂ) (hm : ∀ i, AEStronglyMeasurable (f i) (μ.restrict s)) (C : ℝ)
    (hb : ∀ u, Summable (fun i => ‖f i u‖) ∧ ∑' i, ‖f i u‖ ≤ C) :
    Summable (fun i => ∫ u in s, f i u ∂μ) ∧ ∫ u in s, (∑' i, f i u) ∂μ = ∑' i, ∫ u in s, f i u ∂μ := by
  have hfin : (μ.restrict s) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hs
  have hpt : ∀ u, ∑' i, ‖f i u‖ₑ ≤ ENNReal.ofReal C := by
    intro u
    have := ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (f i u)) (hb u).1
    simp only [ofReal_norm_eq_enorm] at this
    rw [← this]; exact ENNReal.ofReal_le_ofReal (hb u).2
  have hmeas : ∀ i, AEMeasurable (fun u => ‖f i u‖ₑ) (μ.restrict s) := fun i => (hm i).enorm
  have htot : ∑' i, ∫⁻ u, ‖f i u‖ₑ ∂(μ.restrict s) ≠ ⊤ := by
    rw [← MeasureTheory.lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine ⟨?_, MeasureTheory.integral_tsum hm htot⟩
  refine Summable.of_norm_bounded (ENNReal.summable_toReal htot) fun i => ?_
  calc ‖∫ u in s, f i u ∂μ‖ ≤ (∫⁻ u, ENNReal.ofReal ‖f i u‖ ∂(μ.restrict s)).toReal :=
        norm_integral_le_lintegral_norm _
    _ = _ := by simp only [ofReal_norm_eq_enorm]
