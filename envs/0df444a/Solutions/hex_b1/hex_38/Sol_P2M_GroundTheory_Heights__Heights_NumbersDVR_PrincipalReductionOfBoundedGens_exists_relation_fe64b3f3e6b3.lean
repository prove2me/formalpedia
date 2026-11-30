-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_relation_fe64b3f3e6b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:52:09.725973+00:00
-- url     : https://prove2.me/submissions/673a546f-0c37-46bc-ab7e-7f7d90b044fb

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {N : Ideal A} {e : ℕ} (hN : N.spanFinrank ≤ e) (v : Fin (e + 1) → A)
    (hv : ∀ i, v i ∈ N) :
    ∃ c : Fin (e + 1) → A, (∃ i, c i ∉ maximalIdeal A) ∧ ∑ i, c i * v i ∈ maximalIdeal A * N := by
  classical
  have hfg : N.FG := IsNoetherian.noetherian N
  have hrank := IsLocalRing.spanFinrank_eq_finrank_quotient N hfg
  let w : Fin (e + 1) → N ⧸ (maximalIdeal A • (⊤ : Submodule A N)) :=
    fun i => Submodule.Quotient.mk ⟨v i, hv i⟩
  have : Module.Finite A N := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite (A ⧸ maximalIdeal A) (N ⧸ (maximalIdeal A • (⊤ : Submodule A N))) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have hnot : ¬ LinearIndependent (A ⧸ maximalIdeal A) w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, ← hrank] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  choose c hc using fun i => Ideal.Quotient.mk_surjective (I := maximalIdeal A) (g i)
  refine ⟨c, ⟨i, fun h => hi ?_⟩, ?_⟩
  · rw [← hc i]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h
  · have hsum : (maximalIdeal A • (⊤ : Submodule A N)).mkQ (∑ i, c i • (⟨v i, hv i⟩ : N)) = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hc i, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      rfl
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff] at hsum
    simpa [Submodule.coe_sum, Ideal.smul_eq_mul] using hsum
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
