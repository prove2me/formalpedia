-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properEqPoint_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:16.835394+00:00
-- url     : https://prove2.me/submissions/18a5b98f-e6fb-462e-91a7-c66f2eeacd58

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_8d.hex_1d.Thm_ProperEqExtensive_Sec2_properEq_imp_perfectEq
import Theorems.hex_bb.hex_71.Thm_ProperEqExtensive_Sec2_perfectEq_isMixed
import Theorems.hex_b6.hex_0c.Thm_ProperEqExtensive_Sec2_properEq_closed

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEqPoint_closed' {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (xk : ℕ → ∀ i, κ i → ℝ) (x : ∀ i, κ i → ℝ)
    (hk : ∀ k, G.IsProperEqPoint (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) :
    G.IsProperEqPoint x := by
  choose π hπ hx using hk
  have hmix : ∀ k, NFGame.IsMixedProfile (π k) := fun k =>
    perfectEq_isMixed _ _ (properEq_imp_perfectEq _ _ (hπ k))
  have hK : IsCompact (Set.univ.pi fun i => Set.univ.pi fun _ : ↥(G.V i) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, π k ∈ Set.univ.pi fun i => Set.univ.pi fun _ : ↥(G.V i) => Set.Icc (0 : ℝ) 1 := by
    intro k i _ a _
    obtain ⟨hp, hs⟩ := hmix k i
    refine ⟨hp a, ?_⟩
    rw [← hs]
    exact Finset.single_le_sum (fun b _ => hp b) (Finset.mem_univ a)
  obtain ⟨πs, -, φ, hφ, hlimπ⟩ := hK.tendsto_subseq hmem
  refine ⟨πs, properEq_closed _ _ _ (fun k => hπ (φ k)) hlimπ, fun i => ?_⟩
  have hc : Continuous fun π : ∀ i, ↥(G.V i) → ℝ => G.expect π i := by
    unfold VGame.expect
    fun_prop
  have h1 : Tendsto (fun k => G.expect (π (φ k)) i) atTop (𝓝 (G.expect πs i)) :=
    (hc.tendsto πs).comp hlimπ
  have h2 : Tendsto (fun k => xk (φ k) i) atTop (𝓝 (x i)) :=
    (tendsto_pi_nhds.1 hlim i).comp hφ.tendsto_atTop
  have h3 : (fun k => xk (φ k) i) = fun k => G.expect (π (φ k)) i := funext fun k => hx (φ k) i
  rw [h3] at h2
  exact tendsto_nhds_unique h2 h1

end ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology in
theorem solution {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (xk : ℕ → ∀ i, κ i → ℝ) (x : ∀ i, κ i → ℝ)
    (hk : ∀ k, G.IsProperEqPoint (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) :
    G.IsProperEqPoint x :=
  ProperEqExtensive.Sec2.properEqPoint_closed' G xk x hk hlim
