-- Prove2me | solution 1 for GlobalTheory.EmbConj.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:22.899845+00:00
-- url     : https://prove2.me/submissions/459bd270-7e1c-4f89-a6ba-ef58b2696ec8

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EmbConj
theorem _root_.solution (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ γ : ℂ_[p] ≃+* ℂ_[p], (∀ y : PadicAlgCl p, γ (y : ℂ_[p]) = ((σ y : PadicAlgCl p) : ℂ_[p])) ∧
      ∀ z, ‖γ z‖ = ‖z‖ := by
  have hn : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p), ‖g x‖ = ‖x‖ :=
    fun g x => (spectralNorm_eq_of_equiv g x).symm
  have hi : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      Isometry (g : PadicAlgCl p → PadicAlgCl p) :=
    fun g => AddMonoidHomClass.isometry_of_norm g (hn g)
  let γ : ℂ_[p] ≃+* ℂ_[p] := UniformSpace.Completion.mapRingEquiv σ.toRingEquiv
    (hi σ).continuous (hi σ.symm).continuous
  have hc : ∀ y : PadicAlgCl p, γ (y : ℂ_[p]) = ((σ y : PadicAlgCl p) : ℂ_[p]) :=
    fun y => UniformSpace.Completion.map_coe (hi σ).uniformContinuous y
  have hcont : Continuous γ := UniformSpace.Completion.continuous_map
  refine ⟨γ, hc, fun z => ?_⟩
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq hcont.norm continuous_norm
  | ih x => rw [hc, PadicComplex.norm_extends, PadicComplex.norm_extends, hn]
end GlobalTheory.EmbConj
