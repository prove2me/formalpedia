-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.tuo_const
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:44.470136+00:00
-- url     : https://prove2.me/submissions/4643f85d-b84e-401b-9156-da0e09cf3f0e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{A₁ B₁ C₂ : Type*} [UniformSpace B₁] (l : Filter C₂) (f : A₁ → B₁) (s : Set A₁) :
    TendstoUniformlyOn (fun _ : C₂ => f) f l s := by
  intro u hu
  exact Filter.Eventually.of_forall (fun _ x _ => refl_mem_uniformity hu)
