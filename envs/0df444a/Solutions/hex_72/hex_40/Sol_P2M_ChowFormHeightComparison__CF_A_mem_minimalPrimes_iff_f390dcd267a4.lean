-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:28.459142+00:00
-- url     : https://prove2.me/submissions/d6e12345-fecd-4682-a1a8-06f42389fa95

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
import Theorems.hex_cd.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
import Theorems.hex_b3.hex_84.Thm_P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
import Theorems.hex_cd.hex_dc.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_linForm_dbb8208d9c0d
import Theorems.hex_2e.hex_1a.Thm_P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
import Theorems.hex_66.hex_14.Thm_P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48
import Theorems.hex_f1.hex_ec.Thm_P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
import Theorems.hex_51.hex_0e.Thm_P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) (u : Fin m → R)
    (q : Ideal A) [hq : q.IsPrime] :
    pr c t q ∈ (pr c t ⊥ ⊔ Ideal.span {linForm u}).minimalPrimes ↔
      q ∈ (Ideal.span {eval₂Hom c t (linForm u)}).minimalPrimes := by
  have hJ (q' : Ideal A) : pr c t ⊥ ⊔ Ideal.span {linForm u} ≤ pr c t q' ↔
      Ideal.span {eval₂Hom c t (linForm u)} ≤ q' := by
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      mem_pr_homog (isHomog_linForm u), and_iff_right (pr_mono bot_le)]
  refine ⟨fun h => ⟨⟨hq, (hJ q).1 h.1.2⟩, fun q' hq' hle => ?_⟩, fun h => ⟨⟨inferInstance, (hJ q).2 h.1.2⟩,
    fun W hW hle => ?_⟩⟩
  · have := hq'.1
    exact (pr_le_iff hs hk).1 (h.2 ⟨inferInstance, (hJ q').2 hq'.2⟩ (pr_mono hle))
  · have := hW.1
    obtain ⟨W', h1, h2, h3, h4⟩ := exists_core W
    have h5 : pr c t ⊥ ≤ W' := fun g hg => h4 g fun d => hW.2 (Ideal.mem_sup_left (isHomog_pr _ g hg d))
    have h6 : linForm u ∈ W' := h4 _ fun d => by
      rw [homogeneousComponent_of_mem (isHomog_linForm u)]
      split_ifs
      · exact hW.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      · exact W.zero_mem
    obtain ⟨q', hq', rfl⟩ := exists_eq_pr hs hk h1 h2 (fun hX => X_notMem_pr hk q (hle (h3 hX))) h5
    exact (pr_mono (h.2 ⟨hq', (hJ q').1 (sup_le h5 ((Ideal.span_singleton_le_iff_mem _).2 h6))⟩
      ((pr_le_iff hs hk).1 (h3.trans hle)))).trans h3
end ChowFormHeightComparison₂.CF.A
