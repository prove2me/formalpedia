-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.lintegral_fintype_prod_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:38.007828+00:00
-- url     : https://prove2.me/submissions/6e6897ca-3d7d-46b3-bcfd-f80ce37d4a4d

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_b7.hex_0b.Thm_GroundTheory_Automorphic_RestrictedHaar_lintegral_fin_nat_prod_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution {κ : Type*} [Fintype κ] {E : κ → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : κ) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : κ) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : κ) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin κ).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod (fun i ↦ f (e i)) (fun i ↦ hf _)
end GroundTheory.Automorphic.RestrictedHaar
