-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.integrable_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:45.769425+00:00
-- url     : https://prove2.me/submissions/90d6b75b-50f7-44ac-b06e-2ae21b9f8a4f

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_24.hex_a4.Thm_GroundTheory_Global_isCompact_closure_fundamentalSetInfinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {F : (ι → 𝔸[K]) → ℂ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : ι => boxMeasure K) := by
  set C : Set (ι → 𝔸[K]) := Set.univ.pi fun _ =>
    closure (GroundTheory.Global.fundamentalSetInfinite K) ×ˢ
      (GroundTheory.Global.integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
  have hC : IsCompact C := isCompact_univ_pi fun _ =>
    (GroundTheory.Global.isCompact_closure_fundamentalSetInfinite K).prod
      (GroundTheory.Global.isCompact_integralFiniteAdeles K)
  have hDC : (Set.univ.pi fun _ : ι => GroundTheory.Global.fundamentalSet K) ⊆ C := by
    intro X hX p _
    exact ⟨subset_closure (hX p (mem_univ p)).1, (hX p (mem_univ p)).2⟩
  have h1 : IntegrableOn F (Set.univ.pi fun _ : ι => GroundTheory.Global.fundamentalSet K)
      (Measure.pi fun _ => GroundTheory.Global.adeleMeasure K) :=
    (hF.continuousOn.integrableOn_compact hC).mono_set hDC
  rw [IntegrableOn, Measure.restrict_pi_pi] at h1
  exact h1
end GroundTheory.Automorphic.AutomorphicForm
