-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.schur_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:24.150026+00:00
-- url     : https://prove2.me/submissions/cfffde50-d4a6-4454-9cfd-2d9f518569b4

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_32.hex_36.Thm_Formalism_MainNotions_BridgeLemma_continuous_inner_rep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (d : ℝ)
    (hS : SchurOrthogonalityRelation μ σ d) (x1 x2 y1 y2 : H) :
    Integrable (fun g => ⟪y1, σ g x1⟫_ℂ * (starRingEnd ℂ) ⟪y2, σ g x2⟫_ℂ) μ := by
  refine Integrable.mono' ((hS x1 y1).1.add (hS x2 y2).1)
    ((continuous_inner_rep_apply σ hc x1 y1).mul (Complex.continuous_conj.comp (continuous_inner_rep_apply σ hc x2 y2))).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  show ‖⟪y1, σ g x1⟫_ℂ * (starRingEnd ℂ) ⟪y2, σ g x2⟫_ℂ‖ ≤ ‖⟪y1, σ g x1⟫_ℂ‖ ^ 2 + ‖⟪y2, σ g x2⟫_ℂ‖ ^ 2
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [norm_nonneg ⟪y1, σ g x1⟫_ℂ, norm_nonneg ⟪y2, σ g x2⟫_ℂ,
    sq_nonneg (‖⟪y1, σ g x1⟫_ℂ‖ - ‖⟪y2, σ g x2⟫_ℂ‖)]
end Formalism.MainNotions.BridgeLemma
