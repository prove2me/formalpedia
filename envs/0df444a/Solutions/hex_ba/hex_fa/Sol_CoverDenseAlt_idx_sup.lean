-- Prove2me | solution 1 for CoverDenseAlt.idx_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:24.796684+00:00
-- url     : https://prove2.me/submissions/f87aff8e-eca5-4ec0-a9d9-4357f12b38e8

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Theorems.hex_25.hex_d1.Thm_CoverDenseAlt_idx_eq_card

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
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
namespace CoverDenseAlt
theorem _root_.solution {N F G : Submodule R M} (h : N ≤ F) (hd : Disjoint F G) :
    idx (N ⊔ G) (F ⊔ G) = idx N F := by
  rw [idx_eq_card, idx_eq_card]
  let φ : F →ₗ[R] (↥(F ⊔ G) ⧸ (N ⊔ G).comap (F ⊔ G).subtype) :=
    ((N ⊔ G).comap (F ⊔ G).subtype).mkQ ∘ₗ Submodule.inclusion le_sup_left
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨f, hf⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simp only [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
      Submodule.coe_inclusion]
    have : f - (f + g) = -g := by abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.mem_sup_right hg)
  have hker : LinearMap.ker φ = N.comap F.subtype := by
    ext ⟨x, hx⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion]
    constructor
    · intro hxs
      obtain ⟨n, hn, g, hg, hng⟩ := Submodule.mem_sup.mp hxs
      have hgF : g ∈ F := by
        have : g = x - n := by rw [← hng]; abel
        rw [this]
        exact F.sub_mem hx (h hn)
      have hg0 : g = 0 := by
        have := hd.le_bot ⟨hgF, hg⟩
        simpa using this
      rw [← hng, hg0, add_zero]
      exact hn
    · intro hn
      exact Submodule.mem_sup_left hn
  rw [← hker]
  exact (Nat.card_congr (φ.quotKerEquivOfSurjective hsurj).toEquiv).symm
end CoverDenseAlt
