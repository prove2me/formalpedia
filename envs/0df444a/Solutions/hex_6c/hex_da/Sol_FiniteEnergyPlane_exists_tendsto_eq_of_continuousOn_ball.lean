-- Prove2me | solution 1 for FiniteEnergyPlane.exists_tendsto_eq_of_continuousOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:29:33.719084+00:00
-- url     : https://prove2.me/submissions/9753d0df-1216-4cc2-b0af-d2dfe8a6ebd7

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous real function on a disc has a level set with a non-isolated point. -/
theorem exists_tendsto_eq_of_continuousOn_ball_aux (c : ℂ → ℝ) (z₁ : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn c (ball z₁ r)) :
    ∃ z ∈ ball z₁ r, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) ∧
      ∀ k, s k ∈ ball z₁ r ∧ s k ≠ z ∧ c (s k) = c z := by
  classical
  by_cases hconst : ∀ y ∈ ball z₁ (r / 2), c y = c z₁
  · refine ⟨z₁, mem_ball_self hr, fun k => z₁ + (((r / 4) / ((k : ℝ) + 1) : ℝ) : ℂ), ?_, ?_⟩
    · have h0 : Tendsto (fun k : ℕ => (r / 4) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h1 : Tendsto (fun k : ℕ => (((r / 4) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [Function.comp_def] using this
      simpa using (tendsto_const_nhds (x := z₁)).add h1
    · intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpos : 0 < (r / 4) / ((k : ℝ) + 1) := by positivity
      have hle : (r / 4) / ((k : ℝ) + 1) ≤ r / 4 := by
        rw [div_le_iff₀ hk]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hd : dist (z₁ + (((r / 4) / ((k : ℝ) + 1) : ℝ) : ℂ)) z₁ = (r / 4) / ((k : ℝ) + 1) := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
      have hb2 : z₁ + (((r / 4) / ((k : ℝ) + 1) : ℝ) : ℂ) ∈ ball z₁ (r / 2) := by
        rw [mem_ball, hd]; linarith
      refine ⟨ball_subset_ball (by linarith) hb2, ?_, hconst _ hb2⟩
      intro h
      have := congrArg (fun x => dist x z₁) h
      simp only [dist_self] at this
      rw [hd] at this; linarith
  · push_neg at hconst
    obtain ⟨p, hp, hcp⟩ := hconst
    set τ : ℝ := (c p + c z₁) / 2 with hτ
    set K : Set ℂ := closedBall z₁ (3 * r / 4) with hK
    have hKr : K ⊆ ball z₁ r := closedBall_subset_ball (by linarith)
    set F : Set ℂ := {y | y ∈ K ∧ c y = τ} with hF
    have hFcl : IsClosed F := by
      have := (hc.mono hKr).preimage_isClosed_of_isClosed isClosed_closedBall
        (isClosed_singleton (x := τ))
      convert this using 1
      ext y; simp [hF]
    have hFinf : F.Infinite := by
      intro hfin
      set ψ : ℂ → ℂ := fun x => z₁ + ((3 * r / 4 : ℝ) : ℂ) * (Homeomorph.unitBall x : ℂ) with hψ
      have hψc : Continuous ψ := continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp Homeomorph.unitBall.continuous))
      have h34 : (0 : ℝ) < 3 * r / 4 := by positivity
      have hψinj : Function.Injective ψ := by
        intro x y hxy
        simp only [hψ, add_right_inj] at hxy
        have hne : ((3 * r / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h34.ne'
        exact Homeomorph.unitBall.injective (Subtype.ext (mul_left_cancel₀ hne hxy))
      have hψball : ∀ x, ψ x ∈ ball z₁ (3 * r / 4) := by
        intro x
        have h := (Homeomorph.unitBall x).2
        rw [mem_ball_zero_iff] at h
        rw [mem_ball, dist_eq_norm, hψ]
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h34]
        nlinarith
      have hψsurj : ∀ y ∈ ball z₁ (3 * r / 4), ∃ x, ψ x = y := by
        intro y hy
        have h34' : ((3 * r / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h34.ne'
        have hm : ((3 * r / 4 : ℝ) : ℂ)⁻¹ * (y - z₁) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos h34]
          rw [mem_ball, dist_eq_norm] at hy
          rw [inv_mul_lt_iff₀ h34]; linarith
        refine ⟨Homeomorph.unitBall.symm ⟨_, hm⟩, ?_⟩
        simp only [hψ, Homeomorph.apply_symm_apply]
        field_simp
        ring
      set G : Set ℂ := ψ ⁻¹' F with hG
      have hGc : G.Countable := hfin.countable.preimage hψinj
      have hrank : 1 < Module.rank ℝ ℂ := by
        rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
      have hpc := (hGc.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
      have hcψ : ContinuousOn (fun x => c (ψ x)) Gᶜ :=
        (hc.comp_continuous hψc fun x => ball_subset_ball (by linarith) (hψball x)).continuousOn
      have hpb : p ∈ ball z₁ (3 * r / 4) := ball_subset_ball (by linarith) hp
      have hzb : z₁ ∈ ball z₁ (3 * r / 4) := mem_ball_self h34
      obtain ⟨xp, hxp⟩ := hψsurj p hpb
      obtain ⟨xz, hxz⟩ := hψsurj z₁ hzb
      have hnotG : ∀ x, c (ψ x) ≠ τ → x ∈ Gᶜ := fun x hx hxG => hx hxG.2
      have hτp : c p ≠ τ := by rw [hτ]; intro h; apply hcp; linarith
      have hτz : c z₁ ≠ τ := by rw [hτ]; intro h; apply hcp; linarith
      have hxpG : xp ∈ Gᶜ := hnotG xp (by rw [hxp]; exact hτp)
      have hxzG : xz ∈ Gᶜ := hnotG xz (by rw [hxz]; exact hτz)
      have hmem : τ ∈ (fun x => c (ψ x)) '' Gᶜ := by
        rcases le_total (c p) (c z₁) with hle | hle
        · apply hpc.intermediate_value hxpG hxzG hcψ
          simp only [hxp, hxz]; constructor <;> (rw [hτ]; linarith)
        · apply hpc.intermediate_value hxzG hxpG hcψ
          simp only [hxp, hxz]; constructor <;> (rw [hτ]; linarith)
      obtain ⟨x, hxG, hxτ⟩ := hmem
      exact hxG ⟨ball_subset_closedBall (hψball x), hxτ⟩
    obtain ⟨z, hzK, hacc⟩ := hFinf.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _)
      (fun y hy => hy.1)
    have hzF : z ∈ F := hFcl.closure_subset (hacc.clusterPt.mem_closure)
    have hzc : z ∈ closure (F \ {z}) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨y, ⟨hyU, hyF⟩, hyz⟩ := accPt_iff_nhds.1 hacc U hU
      exact ⟨y, hyU, hyF, hyz⟩
    obtain ⟨s, hsF, hs⟩ := mem_closure_iff_seq_limit.1 hzc
    refine ⟨z, hKr hzK, s, hs, fun k => ⟨hKr (hsF k).1.1, (hsF k).2, ?_⟩⟩
    rw [(hsF k).1.2, hzF.2]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology

theorem solution (c : ℂ → ℝ) (z₁ : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn c (ball z₁ r)) :
    ∃ z ∈ ball z₁ r, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) ∧
      ∀ k, s k ∈ ball z₁ r ∧ s k ≠ z ∧ c (s k) = c z :=
  exists_tendsto_eq_of_continuousOn_ball_aux c z₁ r hr hc
