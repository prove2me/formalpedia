-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.Bop_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:47.621928+00:00
-- url     : https://prove2.me/submissions/27bda7ab-d3de-4de0-8bb5-6f020bc8ce58

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_12.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_left
import Theorems.hex_e5.hex_45.Thm_Formalism_MainNotions_BridgeCSchur_Bop_inner
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution [μ.IsMulLeftInvariant] (h : SqRep μ ρ) (h' : SqRep μ ρ') (v : H) (v' : H') (a : G) (w' : H') :
    Bop h h' v v' (ρ' a w') = ρ a (Bop h h' v v' w') := by
  apply ext_inner_left ℂ
  intro w
  have hinv : ∀ x : H', ρ' a⁻¹ (ρ' a x) = x := fun x => by
    have := h'.inv_apply a⁻¹ x
    rwa [inv_inv] at this
  have e1 : ⟪w, ρ a (Bop h h' v v' w')⟫_ℂ = ⟪ρ a⁻¹ w, Bop h h' v v' w'⟫_ℂ := by
    rw [h.inner_left a⁻¹ w, inv_inv]
  rw [e1, Bop_inner h h' v w v' (ρ' a w'), Bop_inner h h' v (ρ a⁻¹ w) v' w']
  have e : ∀ g, ⟪ρ a⁻¹ w, ρ g v⟫_ℂ * star ⟪w', ρ' g v'⟫_ℂ
      = ⟪w, ρ (a * g) v⟫_ℂ * star ⟪ρ' a w', ρ' (a * g) v'⟫_ℂ := by
    intro g
    rw [h.inner_left a⁻¹ w, inv_inv, h'.inner_left a w', h.mul, h'.mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinv]
  simp_rw [e]
  first
  | exact (integral_mul_left_eq_self (fun g => ⟪w, ρ g v⟫_ℂ * star ⟪ρ' a w', ρ' g v'⟫_ℂ) a).symm
  | exact (integral_mul_left_eq_self (μ := μ) (fun g => ⟪w, ρ g v⟫_ℂ * star ⟪ρ' a w', ρ' g v'⟫_ℂ) a).symm
end Formalism.MainNotions.BridgeCSchur
