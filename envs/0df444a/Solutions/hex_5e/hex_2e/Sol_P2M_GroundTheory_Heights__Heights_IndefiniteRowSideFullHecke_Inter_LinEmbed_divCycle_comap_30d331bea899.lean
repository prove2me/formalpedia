-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_divCycle_comap_30d331bea899
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:51.695136+00:00
-- url     : https://prove2.me/submissions/e3788c6d-cbb2-46ca-a1c6-8b84c1dee1df

import Mathlib
import Definitions.hex_eb.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LinEmbedSt
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_c5.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LinEmbedAlg
import Theorems.hex_3e.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_comap_sup_span_9f6525b23a23
import Theorems.hex_97.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_multAt_comap_e694e82c2a93
import Theorems.hex_ad.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_comap_injective_246c205319c0
import Theorems.hex_1a.hex_34.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_mem_divSupp_comap_iff_47c71769b698
import Theorems.hex_e5.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_divCycle_apply_of_mem
import Theorems.hex_4a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_divCycle_apply_of_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.LinEmbed
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K K' : Type} [Fintype K] [Fintype K'] {ι : K → Type} {ι' : K' → Type}
  [∀ k, Fintype (ι k)] [∀ k', Fintype (ι' k')] {e : K' ≃ K} {A : ∀ k', ι' k' → ι (e k') → F}
variable (hA : ∀ k', Function.Injective (Matrix.of (A k')).mulVec)
include hA
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.LinEmbed
theorem _root_.solution (V : Ideal (MRingOver F ι)) (f : MRingOver F ι') :
    divCycle (V.comap (blockLinSubst e A).toRingHom) f =
      Finsupp.mapDomain (Ideal.comap (blockLinSubst e A).toRingHom) (divCycle V (blockLinSubst e A f)) := by
  ext W'
  by_cases hW : W' ∈ Set.range (Ideal.comap (blockLinSubst e A).toRingHom)
  · obtain ⟨W, rfl⟩ := hW
    rw [Finsupp.mapDomain_apply (comap_injective hA)]
    by_cases hs : W ∈ divSupp V (blockLinSubst e A f)
    · rw [DivisorCycleSwap.divCycle_apply_of_mem hs, DivisorCycleSwap.divCycle_apply_of_mem ((mem_divSupp_comap_iff hA V W f).mpr hs),
        comap_sup_span hA]
      have : W.IsPrime := hs.1.1.1
      exact multAt_comap hA _ _
    · rw [DivisorCycleSwap.divCycle_apply_of_not_mem hs,
        DivisorCycleSwap.divCycle_apply_of_not_mem (mt (mem_divSupp_comap_iff hA V W f).mp hs)]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hW, DivisorCycleSwap.divCycle_apply_of_not_mem]
    intro h
    apply hW
    have h1 := h.1
    rw [comap_sup_span hA, Ideal.comap_minimalPrimes_eq_of_surjective (surj hA)] at h1
    obtain ⟨W, -, rfl⟩ := h1
    exact ⟨W, rfl⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.LinEmbed
