-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tSub_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:59.964183+00:00
-- url     : https://prove2.me/submissions/1ad488ac-ecdd-4da8-86b5-2fa8fa9efed7

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable (hD : IsDerivedOn ε σ D E) {S : Submodule ℂ (TensorProduct ℂ D (Fock n))} [FiniteDimensional ℂ S]
  (hSK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ S, wK hD hk y ∈ S)
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {γ : Fin n → ℝ} (hS : IsKIrrHW ε (diagE ε (eT E) cpT cmT) γ S) : Nontrivial (TSub S) := by
  obtain ⟨_, _, _, w, hwS, hw0, _⟩ := hS
  refine ⟨⟨(show TSub S from ⟨w, hwS⟩), 0, fun h => hw0 ?_⟩⟩
  have := congrArg (tsubVal S) h
  rwa [map_zero] at this
end ReciprocityTheory.ChartRestriction.DS.TRGap
