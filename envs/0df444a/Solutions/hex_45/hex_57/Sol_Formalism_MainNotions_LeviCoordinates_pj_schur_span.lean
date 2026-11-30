-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_schur_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:18:52.171531+00:00
-- url     : https://prove2.me/submissions/c030de9f-cb94-4daf-8a95-8542e46f8163

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_d8.hex_57.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_span
import Theorems.hex_f0.hex_65.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_diag
import Theorems.hex_2f.hex_0a.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_pure
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) :
    ∀ x ∈ Submodule.span ℂ (Set.range X.tens), ∀ y ∈ Submodule.span ℂ (Set.range X.tens),
      Integrable (fun g => ‖⟪y, X.σs g x⟫_ℂ‖ ^ 2) (muInf X) ∧
        ∫ g, ‖⟪y, X.σs g x⟫_ℂ‖ ^ 2 ∂(muInf X) = ‖x‖ ^ 2 * ‖y‖ ^ 2 / fdegAll X.I X.σ X.w := by
  intro x hx y hy
  refine pj_Q_diag (pj_Q_span ?_ x hx y hy x hx y hy)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨a', rfl⟩ _ ⟨b', rfl⟩
  exact pj_Q_pure D h1 X hX a b a' b'
end Formalism.MainNotions.LeviCoordinates
