-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.urep_sdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:00:06.543455+00:00
-- url     : https://prove2.me/submissions/4d0fd6d1-c4f0-4103-9321-2246e8d04c60

import Definitions.hex_9e.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_OfDInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RealSmulCj
import Theorems.hex_3f.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_inUJ_sub
import Theorems.hex_ad.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_sub_mul
import Theorems.hex_9d.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) :
    IsURepOn (UJset (ε ∘ Fin.rev)) (sdd σ) := by
  obtain ⟨⟨h1, hm⟩, hn, hc⟩ := hσ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold sdd; rw [sub_one, h1]; rfl
  · intro a ha b hb; unfold sdd; rw [sub_mul, hm _ (inUJ_sub ha) _ (inUJ_sub hb)]; rfl
  · intro g hg v; exact hn _ (inUJ_sub hg) (ofCj v)
  · intro v
    have hcs : Continuous (sub : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
      continuous_id.matrix_submatrix _ _
    exact (hc (ofCj v)).comp hcs.continuousOn (fun g hg => inUJ_sub hg)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
