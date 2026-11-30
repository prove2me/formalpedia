-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HolomorphicImplicitGraph_exists_coordSplitting_e16b4bef2921
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T03:27:30.358851+00:00
-- url     : https://prove2.me/submissions/f10e2b43-74f6-4ddc-b017-0700b4bc7986

import Mathlib
import Definitions.hex_b0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsHolomorphicImplicitGraph
import Definitions.hex_ce.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PHolomorphicImplicitGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Module Function
noncomputable section
open GroundTheory.Heights₂.Heights.HolomorphicImplicitGraph
namespace GroundTheory.Heights₂.Heights.HolomorphicImplicitGraph
theorem _root_.solution {n m : ℕ} (L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin (n - m) → ℂ))
    (hL : finrank ℂ (LinearMap.ker L) = m) :
    ∃ e : Fin n ≃ Fin m ⊕ Fin (n - m), ∀ v : EuclideanSpace ℂ (Fin n),
      (∀ j k, e j = Sum.inl k → v j = 0) → L v = 0 → v = 0 := by
  classical
  have hmn : m ≤ n := by
    have := Submodule.finrank_le (LinearMap.ker L)
    simpa [hL] using this
  have hrange : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := LinearMap.finrank_range_add_finrank_ker L
    simp only [finrank_euclideanSpace_fin, hL] at this
    simp only [Module.finrank_fin_fun]
    omega
  let w : Fin n → (Fin (n - m) → ℂ) := fun j => L (EuclideanSpace.single j 1)
  have hw : Submodule.span ℂ (Set.range w) = ⊤ := by
    rw [← hrange, LinearMap.range_eq_map, ← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq,
      Submodule.map_span, ← Set.range_comp]
    congr 2
    ext j
    simp [w]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ w
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = n - m := by
    have := finrank_span_eq_card hli
    rw [hsp, hw, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let s : Set (Fin n) := Set.range a
  have hcs : Fintype.card s = n - m := by
    rw [← hcardκ]
    exact Fintype.card_congr (Equiv.ofInjective a ha).symm
  have hcc : Fintype.card (sᶜ : Set (Fin n)) = m := by
    rw [Fintype.card_compl_set, hcs, Fintype.card_fin]
    omega
  let eS : s ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcs
  let eM : (sᶜ : Set (Fin n)) ≃ Fin m := Fintype.equivFinOfCardEq hcc
  let e : Fin n ≃ Fin m ⊕ Fin (n - m) :=
    (Equiv.Set.sumCompl s).symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr eM eS))
  refine ⟨e, fun v hv hLv => ?_⟩
  have hout : ∀ j ∉ s, v j = 0 := fun j hj =>
    hv j (eM ⟨j, hj⟩) (by simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hj])
  have hv' : L v = ∑ j, v j • w j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v]
    simp [w, map_sum, map_smul]
  have hsum : ∑ c, v (a c) • w (a c) = 0 := by
    rw [Fintype.sum_of_injective a ha (fun c => v (a c) • w (a c)) (fun j => v j • w j)
      (fun j hj => by rw [hout j hj, zero_smul]) (fun c => rfl), ← hv', hLv]
  have hin : ∀ c, v (a c) = 0 := Fintype.linearIndependent_iff.1 hli (fun c => v (a c)) hsum
  refine PiLp.ext fun j => ?_
  by_cases hj : j ∈ s
  · obtain ⟨c, rfl⟩ := hj
    simpa using hin c
  · simpa using hout j hj
end GroundTheory.Heights₂.Heights.HolomorphicImplicitGraph
