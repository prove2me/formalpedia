-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.schur_orth_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:29:34.477148+00:00
-- url     : https://prove2.me/submissions/c3bf7262-7152-49f5-b4cc-d1f92233326e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_e5.hex_45.Thm_Formalism_MainNotions_BridgeCSchur_Bop_inner
import Theorems.hex_51.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_Bop_tw
import Theorems.hex_51.hex_6f.Thm_Formalism_MainNotions_BridgeCSchur_equiv_of_intertwiner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)} {ρ' : G → (H' →L[ℂ] H')}
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [μ.IsMulLeftInvariant] (h : SqRep μ ρ) (h' : SqRep μ ρ')
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirr' : ∀ S : Submodule ℂ H', IsClosed (S : Set H') → (∀ g, ∀ v ∈ S, ρ' g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hne : ¬ ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g v, U (ρ g v) = ρ' g (U v)) (v w : H) (v' w' : H') :
    ∫ g, ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ' g v'⟫_ℂ ∂μ = 0 := by
  have hB : Bop h h' v v' = 0 := by
    by_contra hB
    exact hne (equiv_of_intertwiner h h' hirr hirr' _ (fun a w' => Bop_tw h h' v v' a w') hB)
  rw [← Bop_inner h h' v w v' w', hB, ContinuousLinearMap.zero_apply, inner_zero_right]
end Formalism.MainNotions.BridgeCSchur
