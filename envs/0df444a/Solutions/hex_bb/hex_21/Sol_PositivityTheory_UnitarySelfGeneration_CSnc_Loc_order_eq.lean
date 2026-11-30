-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.Loc.order_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:46.848581+00:00
-- url     : https://prove2.me/submissions/d532900b-1b92-4ff3-be70-4522cdc70471

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Theorems.hex_cd.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_mem_iff
import Theorems.hex_ae.hex_e9.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_le_generic
import Theorems.hex_fa.hex_83.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_tendsto_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
namespace PositivityTheory.UnitarySelfGeneration.CSnc
namespace Loc
theorem _root_.solution (hL : IsPotential A L) (hs : IsSection A L s) {x x' : X}
    {ψ ψ' : OpenPartialHomeomorph X (Fin e → ℂ)} {σ σ' : Fin n → Option (Fin e)} {mm mm' : Fin e → ℕ}
    (h : Loc A L s W x ψ σ mm) (h' : Loc A L s W x' ψ' σ' mm') {y : X} (hy : y ∈ ψ.source) (hy' : y ∈ ψ'.source)
    {k : Fin n} {i i' : Fin e} (hk : σ k = some i) (hk' : σ' k = some i') (hyW : y ∈ W k) : mm i = mm' i' := by
  classical
  have hi : ψ y i = 0 := by
    obtain ⟨j, hj, h0⟩ := (h.mem_iff hy k).mp hyW
    rw [hk] at hj
    rwa [Option.some.inj hj]
  let v : ℂ → Fin e → ℂ := fun t => Function.update (fun j => ψ y j + t) i 0
  have t1 : Tendsto v (𝓝[≠] 0) (𝓝 (ψ y)) := by
    have hc : Continuous v := Continuous.update (by fun_prop) i continuous_const
    have h0 : v 0 = ψ y := by
      simp only [v, add_zero]
      rw [← hi, Function.update_eq_self]
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, ψ y j + t ≠ 0 := eventually_all.mpr fun j => by
    by_cases hj : ψ y j = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hj, zero_add]
      exact ht
    · exact nhdsWithin_le_nhds (ContinuousAt.eventually_ne (g := fun t : ℂ => ψ y j + t) (by fun_prop)
        (by simpa using hj))
  obtain ⟨t, h1, h2, h3⟩ := (t2.and ((t1.eventually (ψ.open_target.mem_nhds (ψ.map_source hy))).and
    (((tendsto_symm ψ hy).comp t1).eventually (ψ'.open_source.mem_nhds hy')))).exists
  have h4 := ψ.map_target h2
  have h5 : ψ.symm (v t) ∈ W k := (h.mem_iff h4 k).mpr ⟨i, hk, by rw [ψ.right_inv h2]; simp [v]⟩
  have h6 : ∀ k', k' ≠ k → ψ.symm (v t) ∉ W k' := by
    intro k' hne hm
    obtain ⟨j, hj, h0⟩ := (h.mem_iff h4 k').mp hm
    rw [ψ.right_inv h2] at h0
    by_cases hji : j = i
    · exact hne (h.2.2.2.1 k' k i (hji ▸ hj) hk)
    · simp only [v, Function.update_of_ne hji] at h0
      exact h1 j h0
  exact le_antisymm (h'.le_generic hL hs h h3 h4 hk' hk h5 h6) (h.le_generic hL hs h' h4 h3 hk hk' h5 h6)
end Loc
end PositivityTheory.UnitarySelfGeneration.CSnc
