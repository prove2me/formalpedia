-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.convolution_kernel_prod_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:25.971166+00:00
-- url     : https://prove2.me/submissions/6cdda908-a019-4e08-a4b1-240e7d0f4863

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_45.hex_47.Thm_Formalism_MainNotions_BridgeLemma_matrix_coefficient_norm_le
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution [μ.IsMulLeftInvariant] [SigmaFinite μ] (φ : G → ℂ) (hφc : Continuous φ) (hφi : Integrable φ μ)
    (π : G →* (Hp →L[ℂ] Hp)) (hU : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x) (x : G) (u y : Hp) :
    Integrable (Function.uncurry fun g h => φ g * φ (x⁻¹ * g⁻¹ * h) * ⟪u, π h y⟫_ℂ) (μ.prod μ) := by
  have hmp : MeasurePreserving (fun z : G × G => (z.1, z.1⁻¹ * z.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_inv_mul (μ := μ) (ν := μ)
  have hF : Integrable (fun z : G × G => φ z.1 * φ (x⁻¹ * z.2)) (μ.prod μ) :=
    hφi.mul_prod (hφi.comp_mul_left x⁻¹)
  have hF2 : Integrable (fun z : G × G => φ z.1 * φ (x⁻¹ * (z.1⁻¹ * z.2))) (μ.prod μ) :=
    (hmp.integrable_comp hF.aestronglyMeasurable).2 hF
  have h1 : Continuous fun z : G × G => φ z.1 := hφc.comp continuous_fst
  have h2' : Continuous fun z : G × G => x⁻¹ * z.1⁻¹ * z.2 := by fun_prop
  have h2 : Continuous fun z : G × G => φ (x⁻¹ * z.1⁻¹ * z.2) := hφc.comp h2'
  have h3 : Continuous fun z : G × G => π z.2 y := (hc y).comp continuous_snd
  have h4 : Continuous fun z : G × G => ⟪u, π z.2 y⟫_ℂ := continuous_const.inner h3
  have h5 : Continuous fun z : G × G => φ z.1 * φ (x⁻¹ * z.1⁻¹ * z.2) * ⟪u, π z.2 y⟫_ℂ :=
    (h1.mul h2).mul h4
  refine Integrable.mono' (hF2.norm.mul_const (‖u‖ * ‖y‖)) h5.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  show ‖φ z.1 * φ (x⁻¹ * z.1⁻¹ * z.2) * ⟪u, π z.2 y⟫_ℂ‖ ≤ ‖φ z.1 * φ (x⁻¹ * (z.1⁻¹ * z.2))‖ * (‖u‖ * ‖y‖)
  rw [norm_mul (φ z.1 * φ (x⁻¹ * z.1⁻¹ * z.2)), mul_assoc x⁻¹]
  exact mul_le_mul_of_nonneg_left (matrix_coefficient_norm_le π hU u y z.2) (norm_nonneg _)
end Formalism.MainNotions.BridgeLemma
