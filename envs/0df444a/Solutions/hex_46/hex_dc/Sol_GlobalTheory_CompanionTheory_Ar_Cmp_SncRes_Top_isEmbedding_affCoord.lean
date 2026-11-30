-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.isEmbedding_affCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:55:23.4869+00:00
-- url     : https://prove2.me/submissions/0a545774-28f0-41e8-88aa-1fd2b2d2f597

import Mathlib
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Theorems.hex_3c.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_continuousOn_proj
import Theorems.hex_80.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_mem_src_iff
import Theorems.hex_3c.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_affCoord_rep
import Theorems.hex_12.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_proj_affCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
open MvPolynomial ReciprocityTheory.AnForm.R
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MvPolynomial (Σ k, ι k) ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
theorem _root_.solution (p : (k : K) → ι k) :
    Topology.IsEmbedding (fun x : src P p => affCoord p (rep x.1)) := by
  have hc : Continuous (fun x : src P p => affCoord p (rep x.1)) := by
    refine continuous_pi fun q => ?_
    simp only [affCoord_rep p _ (Subtype.prop _)]
    have hv : ∀ r : (Σ k, ι k × ι k), Continuous fun a : src P p => a.1.1 r := fun r =>
      (continuous_apply r).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact Continuous.div (hv _) (hv _) fun x => (mem_src_iff p x.1).1 x.2 q.1
  let U : Set ((Σ k, ι k) → ℂ) := {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
  have hU : ∀ x : src P p, affCoord p (rep x.1) ∈ U := fun x k =>
    ⟨p k, by simpa [affCoord] using x.2 k⟩
  let f : src P p → U := fun x => ⟨_, hU x⟩
  have hf : Continuous f := hc.subtype_mk _
  have hg : Continuous (U.restrict proj) := continuousOn_proj.restrict
  have hgf : U.restrict proj ∘ f = Subtype.val ∘ Subtype.val := by
    funext x; exact proj_affCoord p x.1 x.2
  have he : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf hg
      (hgf ▸ Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  exact Topology.IsEmbedding.subtypeVal.comp he
end GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
