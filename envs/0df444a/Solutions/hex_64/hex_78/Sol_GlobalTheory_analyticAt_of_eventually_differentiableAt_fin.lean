-- Prove2me | solution 1 for GlobalTheory.analyticAt_of_eventually_differentiableAt_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:03.76331+00:00
-- url     : https://prove2.me/submissions/41d35ba7-6815-4157-bb66-0906f0d0ec9c

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymm
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    (φ : E' → E) (b : E') (h : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) : AnalyticAt ℂ φ b := by
  obtain ⟨U, hUb, hU⟩ := h.exists_mem
  obtain ⟨V, hVU, hVo, hbV⟩ := mem_nhds_iff.mp hUb
  let e' : E' ≃L[ℂ] (Fin (Module.finrank ℂ E') → ℂ) :=
    (Module.finBasis ℂ E').equivFun.toContinuousLinearEquiv
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hV' : IsOpen (e'.symm ⁻¹' V) := hVo.preimage e'.symm.continuous
  have hcoord : ∀ i, AnalyticAt ℂ (fun x => e (φ (e'.symm x)) i) (e' b) := by
    intro i
    refine ReciprocityTheory.AnForm.Osgood.osgood _ _ _ hV' ?_ (e' b) (by simpa using hbV)
    intro x hx
    have h1 : DifferentiableAt ℂ φ (e'.symm x) := hU _ (hVU hx)
    have h2 : DifferentiableAt ℂ (fun x => e (φ (e'.symm x))) x :=
      e.differentiableAt.comp x (h1.comp x e'.symm.differentiableAt)
    exact (differentiableAt_apply i _ |>.comp x h2).differentiableWithinAt
  have hpi : AnalyticAt ℂ (fun x => e (φ (e'.symm x))) (e' b) := analyticAt_pi_iff.mpr hcoord
  have h1 : AnalyticAt ℂ (fun x => e (φ (e'.symm x)) ) (e'.toContinuousLinearMap b) := hpi
  have hcomp := (e.symm.toContinuousLinearMap.analyticAt _).comp
      (h1.comp (e'.toContinuousLinearMap.analyticAt b))
  have heq : (⇑e.symm.toContinuousLinearMap ∘ (fun x => e (φ (e'.symm x))) ∘
      ⇑e'.toContinuousLinearMap) = φ := by
    funext y; simp
  rwa [heq] at hcomp
end GlobalTheory
