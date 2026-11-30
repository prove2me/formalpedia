-- Prove2me | solution 1 for LL_XiRectFactor1129.entire_compact_zero_factorization_theorem
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T16:02:48.673346+00:00
-- url     : https://prove2.me/submissions/47413786-4a7e-4d9f-bbcf-5dfbbbc27f46

import Mathlib

open Complex Filter Set Topology
open scoped BigOperators

section -- XiFactorGeneral


open Complex Filter Set Topology
open scoped BigOperators

namespace LL_XiRectFactor1129

private theorem analytic_divisor_eq_nat {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) (htop : analyticOrderAt f z ≠ ⊤) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt htop]
  simp

private theorem analytic_divisor_support {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤) :
    z ∈ (MeromorphicOn.divisor f U).support ↔ z ∈ U ∧ f z = 0 := by
  by_cases hz : z ∈ U
  · rw [Function.mem_support, analytic_divisor_eq_nat hf hz (hfin z)]
    simp only [hz, true_and, Nat.cast_ne_zero]
    have he : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
      have h0 : (analyticOrderNatAt f z : ℕ∞) = 0 ↔ f z ≠ 0 := by
        rw [Nat.cast_analyticOrderNatAt (hfin z), analyticOrderAt_eq_zero]
        simp [hf z hz]
      simpa using h0
    simpa only [not_ne_iff] using not_congr he
  · exact ⟨fun hm => False.elim (hz ((MeromorphicOn.divisor f U).supportWithinDomain hm)),
      fun h => False.elim (hz h.1)⟩

/-- An entire function nonzero at some point admits exact finite zero
factorization on an open neighborhood of any compact subset. -/
theorem entire_compact_zero_factorization {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∃ z : ℂ, f z ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ z ∈ K ∧ f z = 0) ∧
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
          ∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  have ha (z : ℂ) : AnalyticAt ℂ f z := hf.analyticAt z
  obtain ⟨w, hw⟩ := hn
  have hw0 : analyticOrderAt f w = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hw)
  have hfin (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f univ from fun z _ => ha z).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ w) (mem_univ z) (by simp [hw0])
  let D := MeromorphicOn.divisor f univ
  let U := (D.support \ K)ᶜ
  have hU : IsOpen U :=
    (isClosed_of_subset_discrete_closed (sdiff_subset : D.support \ K ⊆ D.support)
      D.discreteSupport (D.closedSupport isClosed_univ)).isOpen_compl
  have hKU : K ⊆ U := fun z hz hz' => hz'.2 hz
  have haU : AnalyticOnNhd ℂ f U := fun z _ => ha z
  have haK : AnalyticOnNhd ℂ f K := fun z _ => ha z
  have hzeros (z : ℂ) : z ∈ (MeromorphicOn.divisor f U).support ↔ z ∈ K ∧ f z = 0 := by
    rw [analytic_divisor_support haU hfin]
    constructor
    · rintro ⟨hz,hfz⟩
      refine ⟨?_,hfz⟩
      by_contra hzK
      exact hz ⟨(analytic_divisor_support (fun z _ => ha z) hfin).mpr ⟨mem_univ z,hfz⟩,hzK⟩
    · exact fun h => ⟨hKU h.1,h.2⟩
  have hDfin : (MeromorphicOn.divisor f U).support.Finite :=
    ((MeromorphicOn.divisor f K).finiteSupport hK).subset fun z hz =>
      (analytic_divisor_support haK hfin).mpr ((hzeros z).mp hz)
  let Z := hDfin.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ K ∧ f z = 0 := by
    simpa only [Z,Set.Finite.mem_toFinset] using hzeros z
  obtain ⟨g,hg,hg0,he⟩ := haU.meromorphicOn.extract_zeros_poles
    (fun z => by rw [(ha z).meromorphicOrderAt_eq]; simpa using hfin z) hDfin
  have hprod : (∏ᶠ u : ℂ, (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) =
      (fun x : ℂ => ∏ u ∈ Z, (x - u) ^ analyticOrderNatAt f u) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := Z) _ (by
      intro u hu
      have hD : MeromorphicOn.divisor f U u ≠ 0 := by
        intro h
        exact hu (by simp [h])
      exact (Set.Finite.mem_toFinset hDfin).mpr hD)]
    ext x
    rw [Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro u hu
    rw [Pi.pow_apply,analytic_divisor_eq_nat haU (hKU ((hZ u).mp hu).1) (hfin u)]
    simp
  rw [hprod] at he
  refine ⟨Z,hZ,U,hU,hKU,g,hg.differentiableOn,fun x hx => hg0 ⟨x,hx⟩,?_⟩
  intro x hx
  have he' : f =ᶠ[𝓝[≠] x] (fun y => (∏ u ∈ Z, (y-u) ^ analyticOrderNatAt f u) * g y) := by
    have hsub : 𝓝[≠] x ≤ codiscreteWithin U := by
      have h : 𝓝[U \ {x}] x ≤ codiscreteWithin U :=
        le_iSup_of_le x (le_iSup (fun _ : x ∈ U => 𝓝[U \ {x}] x) hx)
      rwa [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))] at h
    simpa only [smul_eq_mul, Pi.mul_def] using he.filter_mono hsub
  have hcont : ContinuousAt (fun y : ℂ => (∏ u ∈ Z, (y-u) ^ analyticOrderNatAt f u) * g y) x := by
    have hcg := (hg x hx).continuousAt
    fun_prop
  exact tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm)

end LL_XiRectFactor1129

end

namespace LL_XiRectFactor1129

theorem _root_.solution {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∃ z : ℂ, f z ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ z ∈ K ∧ f z = 0) ∧
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
          ∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := entire_compact_zero_factorization hf hn K hK

end LL_XiRectFactor1129
