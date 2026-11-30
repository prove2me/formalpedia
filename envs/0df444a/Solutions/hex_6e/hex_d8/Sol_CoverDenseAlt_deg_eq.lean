-- Prove2me | solution 1 for CoverDenseAlt.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:06.038734+00:00
-- url     : https://prove2.me/submissions/1407553a-ada0-468b-8c8b-ecfe1ec2d730

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Theorems.hex_25.hex_d1.Thm_CoverDenseAlt_idx_eq_card
import Theorems.hex_b2.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_eq_of_linearIndependent_05efcbd2008c
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution (E : HermitianBundle.{0} K) (F : Submodule (𝓞 K) E.carrier) {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : ι → E.carrier} (hs : LinearIndependent (𝓞 K) s) (hm : ∀ i, s i ∈ F)
    (hc : Fintype.card ι = E.rank F) :
    idx (Submodule.span (𝓞 K) (Set.range s)) F ≠ 0 ∧
      E.degree F = Real.log (idx (Submodule.span (𝓞 K) (Set.range s)) F) -
        (1 / 2) * ∑ σ : K →+* ℂ, Real.log (gramDet E.metric σ s) := by
  let s' : ι → F := fun i => ⟨s i, hm i⟩
  have hs' : LinearIndependent (𝓞 K) s' := LinearIndependent.of_comp F.subtype hs
  have hspan : Submodule.span (𝓞 K) (Set.range s') =
      (Submodule.span (𝓞 K) (Set.range s)).comap F.subtype := by
    have e : (Submodule.span (𝓞 K) (Set.range s')).map F.subtype = Submodule.span (𝓞 K) (Set.range s) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← e, Submodule.comap_map_eq_of_injective F.injective_subtype]
  have hfin : Finite (F ⧸ Submodule.span (𝓞 K) (Set.range s')) := finite_quotient_span hs' hc
  have hdeg := E.degree_eq_of_linearIndependent F hs' hc
  rw [hspan] at hfin hdeg
  refine ⟨?_, ?_⟩
  · rw [idx_eq_card]
    exact Nat.card_pos.ne'
  · rw [hdeg, idx_eq_card]
end CoverDenseAlt
