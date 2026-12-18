-- Prove2me | solution 1 for SuperaddPerm.corollary_4_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:41:15.848587+00:00
-- url     : https://prove2.me/submissions/cee90658-3967-4edd-85a1-eb4e038e90c0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_22.hex_19.Thm_SuperaddPerm_theorem_4_5
import Theorems.hex_d3.hex_47.Thm_SuperaddPerm_proposition_4_3

set_option autoImplicit false

open SuperaddPerm
open Matrix Filter Topology

namespace W3C46

lemma uniformProb_mono {X : Type*} [Fintype X] {E F : X → Prop} (h : ∀ x, E x → F x) :
    StrongConv.uniformProb E ≤ StrongConv.uniformProb F := by
  classical
  unfold StrongConv.uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun a _ => h a))

lemma uniformProb_le_one {X : Type*} [Fintype X] (E : X → Prop) :
    StrongConv.uniformProb E ≤ 1 := by
  classical
  unfold StrongConv.uniformProb
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma omegaK_tendsto (k : ℕ) : Tendsto (fun T : ℝ => OmegaK k T) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun T : ℝ => OmegaK k T) := by
    unfold OmegaK h2
    fun_prop
  have h0 : OmegaK k 0 = 0 := by simp [OmegaK, h2]
  have := hc.tendsto 0
  rwa [h0] at this

/-- There is `ε > 0` with `ε / 2 ≤ 1 - 1/k` and `2 Ω_k(ε/2) < Δ`. -/
lemma exists_eps (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε / 2 ≤ 1 - 1 / (k : ℝ) ∧ 2 * OmegaK k (ε / 2) < Δ := by
  have ht := omegaK_tendsto k
  rw [Metric.tendsto_nhds_nhds] at ht
  obtain ⟨d, hd, hdT⟩ := ht (Δ / 2) (by linarith)
  set T : ℝ := min (d / 2) (1 / 2) with hT
  have hT0 : 0 < T := lt_min (by linarith) (by norm_num)
  have hTd : T < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hT1 : T ≤ 1 / 2 := min_le_right _ _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (1 : ℝ) / 2 ≤ 1 - 1 / (k : ℝ) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨2 * T, by linarith, ?_, ?_⟩
  · rw [show 2 * T / 2 = T by ring]; linarith
  · rw [show 2 * T / 2 = T by ring]
    have := hdT (x := T) (by rw [Real.dist_eq, sub_zero, abs_of_pos hT0]; exact hTd)
    rw [Real.dist_eq, sub_zero] at this
    have := (abs_lt.1 this).2
    linarith

end W3C46

/-- Corollary 4.6 (Random permutation counterexamples), arXiv:2608.25961v2, p. 24. -/
theorem solution (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (hΔ : 0 < Delta k ((q : ℝ) / m)) :
    Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => Nonadditive q R σ))
      atTop (𝓝 1) := by
  obtain ⟨ε, hε, hε1, hΩ⟩ := W3C46.exists_eps k hk _ hΔ
  have h45 := (theorem_4_5 k m q ℓ hk hm hq hqm R hR).2 ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h45 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    apply W3C46.uniformProb_mono
    intro σ hσ
    exact (proposition_4_3 k m q ℓ hk hm hq hqm R hR N hN σ ε hσ (by linarith) hε1).2 hΩ
  · exact Eventually.of_forall fun N => W3C46.uniformProb_le_one _
