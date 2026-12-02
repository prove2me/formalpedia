-- Prove2me | solution 1 for StrongWeakEq.Limit.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:57.629536+00:00
-- url     : https://prove2.me/submissions/33192375-9a8b-4e70-9859-449d66369602

import Theorems.hex_9d.hex_72.Thm_StrongWeakEq_Limit_display_5_12
import Theorems.hex_e5.hex_28.Thm_StrongWeakEq_Limit_display_5_12_generator_form
import Theorems.hex_59.hex_02.Thm_StrongWeakEq_Limit_lemma_5_1
import Theorems.hex_13.hex_d9.Thm_StrongWeakEq_Limit_weak_equilibrium_of_gamma

open Filter Topology StrongWeakEq.Limit StrongWeakEq.Existence StrongWeakEq.Discrete

theorem solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : StrongWeakEq.Existence.Standing D f)
    (h58 : EventuallyNonincreasing D f)
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × (Fin N → ℝ) => f p.1 i p.2) (Set.Ici 0 ×ˢ D i))
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n) (hδanti : Antitone δ) (hδlim : Tendsto δ atTop (𝓝 0))
    (u : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hu : ∀ n, StrongWeakEq.Discrete.IsDEquilibrium (admRows D (δ n)) (kappaN f (δ n)) (u n))
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ StrongWeakEq.Existence.Controls D) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => genOf (δ (φ k)) (u (φ k))) atTop (𝓝 Qs)) :
    (∀ i, ∀ Q ∈ StrongWeakEq.Existence.Controls D, StrongWeakEq.Existence.Gamma f Qs i (Q i) ≤ StrongWeakEq.Existence.Gamma f Qs i (Qs i)) ∧
      StrongWeakEq.Existence.IsWeakEquilibrium D f Qs := by
  have hone : ∀ l : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) l = Pi.single l (1 : ℝ) := by
    intro l; funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hΓ : ∀ i, ∀ Q ∈ Controls D, Gamma f Qs i (Q i) ≤ Gamma f Qs i (Qs i) := by
    intro i Q hQ
    set H : ℕ → Fin N → ℝ := fun k j => dH (kappaN f (δ (φ k))) (u (φ k)) j with hHdef
    have hH : Tendsto H atTop (𝓝 (fun j => payoff f Qs j)) :=
      tendsto_pi_nhds.2 (lemma_5_1 D f hS h58 hcont δ hδpos hδanti hδlim u hu Qs hQs φ hφ hconv)
    have hδφ : Tendsto (fun k => δ (φ k)) atTop (𝓝 0) := hδlim.comp hφ.tendsto_atTop
    set C : ℝ := ∑ l, |Q l l| + 1 with hC
    have hCpos : 0 < C := by
      have : 0 ≤ ∑ l, |Q l l| := Finset.sum_nonneg fun l _ => abs_nonneg _
      linarith
    have hsmall : ∀ᶠ k in atTop, δ (φ k) ≤ 1 / C :=
      hδφ.eventually (ge_mem_nhds (by positivity))
    have key : ∀ᶠ k in atTop, f 0 i (Q i) + H k ⬝ᵥ Q i ≤
        f 0 i (genOf (δ (φ k)) (u (φ k)) i) + H k ⬝ᵥ genOf (δ (φ k)) (u (φ k)) i := by
      filter_upwards [hsmall] with k hk
      set d := δ (φ k) with hd
      have hdpos : 0 < d := hδpos _
      set v : Matrix (Fin N) (Fin N) ℝ := 1 + d • Q with hv
      have hgv : genOf d v = Q := by
        simp only [genOf, hv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul]
      have hvadm : v ∈ DControls (admRows D d) := by
        intro l
        have hrow : v l - Pi.single l (1 : ℝ) = d • Q l := by
          rw [hv]; funext j
          have := congrFun (hone l) j
          simp only [Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply] at this ⊢
          rw [this]; ring
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro j
          have hQl := (hS.rows l) (hQ l)
          by_cases hjl : j = l
          · subst hjl
            have hle : |Q j j| ≤ ∑ m, |Q m m| :=
              Finset.single_le_sum (f := fun m => |Q m m|) (fun m _ => abs_nonneg _)
                (Finset.mem_univ j)
            have h1 : d * |Q j j| ≤ 1 := by
              calc d * |Q j j| ≤ (1 / C) * C := by
                    apply mul_le_mul hk (by linarith) (abs_nonneg _) (by positivity)
                _ = 1 := by field_simp
            have h2 : -(d * |Q j j|) ≤ d * Q j j := by
              rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hdpos.le
            simp [hv, Matrix.one_apply]
            linarith
          · have := hQl.1 j hjl
            simp [hv, Matrix.one_apply, hjl]
            positivity
        · have hQl := (hS.rows l) (hQ l)
          have hsum : ∑ j, Q l j = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hQl.2]; ring
          have : ∑ j, v l j = ∑ j, ((1 : Matrix (Fin N) (Fin N) ℝ) l j + d * Q l j) := by
            simp [hv]
          rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hone l]
          simp
        · rw [hrow, smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul]; exact hQ l
      have h512 := display_5_12 D f hS h58 d hdpos (u (φ k)) (hu _) i v hvadm
      have := (display_5_12_generator_form f d hdpos (H k) v (u (φ k)) i).1 h512
      rwa [hgv] at this
    have hrow : Tendsto (fun k => genOf (δ (φ k)) (u (φ k)) i) atTop (𝓝 (Qs i)) :=
      tendsto_pi_nhds.1 hconv i
    have hdot : ∀ (a : ℕ → Fin N → ℝ) (b : Fin N → ℝ), Tendsto a atTop (𝓝 b) →
        Tendsto (fun k => H k ⬝ᵥ a k) atTop (𝓝 ((fun j => payoff f Qs j) ⬝ᵥ b)) := by
      intro a b ha
      simp only [dotProduct]
      refine tendsto_finsetSum _ fun j _ => ?_
      exact (tendsto_pi_nhds.1 hH j).mul (tendsto_pi_nhds.1 ha j)
    have hL : Tendsto (fun k => f 0 i (Q i) + H k ⬝ᵥ Q i) atTop (𝓝 (Gamma f Qs i (Q i))) := by
      have := (hdot (fun _ => Q i) (Q i) tendsto_const_nhds).const_add (f 0 i (Q i))
      simpa [Gamma, dotProduct_comm] using this
    have hmem : ∀ k, genOf (δ (φ k)) (u (φ k)) i ∈ D i := by
      intro k
      have := ((hu (φ k)).1 i).2
      have e : genOf (δ (φ k)) (u (φ k)) i = (δ (φ k))⁻¹ • (u (φ k) i - Pi.single i 1) := by
        rw [genOf, ← hone i]; rfl
      rw [e]; exact this
    have hf0 : Tendsto (fun k => f 0 i (genOf (δ (φ k)) (u (φ k)) i)) atTop
        (𝓝 (f 0 i (Qs i))) := by
      have hc := hcont i (0, Qs i) ⟨Set.self_mem_Ici, hQs i⟩
      have h2 : Tendsto (fun k => ((0 : ℝ), genOf (δ (φ k)) (u (φ k)) i)) atTop
          (𝓝[Set.Ici 0 ×ˢ D i] ((0 : ℝ), Qs i)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ⟨Set.self_mem_Ici, hmem k⟩⟩
        exact tendsto_const_nhds.prodMk_nhds hrow
      exact hc.tendsto.comp h2
    have hR : Tendsto (fun k => f 0 i (genOf (δ (φ k)) (u (φ k)) i) +
        H k ⬝ᵥ genOf (δ (φ k)) (u (φ k)) i) atTop (𝓝 (Gamma f Qs i (Qs i))) := by
      have := hf0.add (hdot _ _ hrow)
      simpa [Gamma, dotProduct_comm] using this
    exact le_of_tendsto_of_tendsto hL hR key
  exact ⟨hΓ, weak_equilibrium_of_gamma D f hS h58 Qs hQs hΓ⟩
