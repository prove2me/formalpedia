-- Prove2me | solution 1 for FiniteEnergyPlane.exists_tendstoUniformlyOn_of_norm_fderivWithin_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T08:55:15.73722+00:00
-- url     : https://prove2.me/submissions/2dfa314d-17a8-4a3f-b84c-f2325ba47e90

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence



namespace FiniteEnergyPlane

open Metric Filter Topology Set

theorem exists_tendstoUniformlyOn_of_norm_fderivWithin_le_aux {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {s : Set X}
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (a : ℕ → X → W) (a' : ℕ → X → X →L[ℝ] W)
    (ha : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (a ν) (a' ν x) s x)
    (hM : ∀ K ⊆ s, IsCompact K → ∃ M : ℝ, ∀ ν, ∀ x ∈ K, ‖a' ν x‖ ≤ M)
    (hint : ∀ K ⊆ interior s, IsCompact K → UniformCauchySeqOn a atTop K) :
    ∃ b : X → W, ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn a b atTop K := by
  obtain ⟨p, hp⟩ := hs'
  have hcauchy : ∀ K ⊆ s, IsCompact K → UniformCauchySeqOn a atTop K := by
    intro K hK hKc
    set C : Set X := (fun q : X × ℝ => q.1 + q.2 • (p - q.1)) '' (K ×ˢ Icc 0 1) with hC_def
    have hCc : IsCompact C := (hKc.prod isCompact_Icc).image (by fun_prop)
    have hCs : C ⊆ s := by
      rintro _ ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
      have := hs.add_smul_sub_mem (hK hx) (interior_subset hp) hθ
      exact this
    obtain ⟨M, hMb⟩ := hM C hCs hCc
    set M' := max M 0
    have hM' : ∀ ν, ∀ x ∈ C, ‖a' ν x‖ ≤ M' := fun ν x hx => (hMb ν x hx).trans (le_max_left _ _)
    have hM'0 : 0 ≤ M' := le_max_right _ _
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, ‖p - x‖ ≤ R :=
      (hKc.image (continuous_const.sub continuous_id)).isBounded.exists_norm_le.imp
        fun R hR x hx => hR _ ⟨x, hx, rfl⟩
    set R' := max R 0
    have hR' : ∀ x ∈ K, ‖p - x‖ ≤ R' := fun x hx => (hR x hx).trans (le_max_left _ _)
    have hR'0 : 0 ≤ R' := le_max_right _ _
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set t : ℝ := min 1 (ε / (4 * (M' + 1) * (R' + 1))) with ht_def
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htε : t ≤ ε / (4 * (M' + 1) * (R' + 1)) := min_le_right _ _
    set Kt : Set X := (fun x => x + t • (p - x)) '' K
    have hKtc : IsCompact Kt := hKc.image (by fun_prop)
    have hKti : Kt ⊆ interior s := by
      rintro _ ⟨x, hx, rfl⟩
      exact hs.add_smul_sub_mem_interior (hK hx) hp ⟨ht0, ht1⟩
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (hint Kt hKti hKtc) (ε / 2) (by positivity)
    -- each `a ν` moves by at most `ε / 4` between `x` and its push towards `p`
    have hmove : ∀ ν, ∀ x ∈ K, dist (a ν x) (a ν (x + t • (p - x))) ≤ ε / 4 := by
      intro ν x hx
      set y := x + t • (p - x)
      have hSC : segment ℝ x y ⊆ C := by
        rw [segment_eq_image']
        rintro _ ⟨θ, hθ, rfl⟩
        refine ⟨(x, θ * t), ⟨hx, ?_, ?_⟩, ?_⟩
        · exact mul_nonneg hθ.1 ht0.le
        · exact (mul_le_mul hθ.2 ht1 ht0.le zero_le_one).trans (by norm_num)
        · simp only [y, add_sub_cancel_left, smul_smul]
      have hder : ∀ w ∈ segment ℝ x y, HasFDerivWithinAt (a ν) (a' ν w) (segment ℝ x y) w :=
        fun w hw => (ha ν w (hCs (hSC hw))).mono (hSC.trans hCs)
      have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder
        (fun w hw => hM' ν w (hSC hw)) (convex_segment x y) (left_mem_segment ℝ x y)
        (right_mem_segment ℝ x y)
      rw [dist_comm, dist_eq_norm]
      refine this.trans ?_
      have hyx : ‖y - x‖ = t * ‖p - x‖ := by
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      rw [hyx]
      calc M' * (t * ‖p - x‖) ≤ (M' + 1) * (t * (R' + 1)) := by
            gcongr
            · linarith
            · linarith [hR' x hx]
        _ = t * (4 * (M' + 1) * (R' + 1)) / 4 := by ring
        _ ≤ ε / (4 * (M' + 1) * (R' + 1)) * (4 * (M' + 1) * (R' + 1)) / 4 := by gcongr
        _ = ε / 4 := by field_simp
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hy : x + t • (p - x) ∈ Kt := ⟨x, hx, rfl⟩
    calc dist (a m x) (a n x) ≤ dist (a m x) (a m (x + t • (p - x))) +
          dist (a m (x + t • (p - x))) (a n (x + t • (p - x))) +
          dist (a n (x + t • (p - x))) (a n x) := dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 2 + ε / 4 := by
          have h1 := hmove m x hx
          have h2 := hN m hm n hn _ hy
          have h3 := hmove n x hx
          rw [dist_comm] at h3
          linarith
      _ = ε := by ring
  have hlim : ∀ x ∈ s, ∃ c, Tendsto (fun ν => a ν x) atTop (𝓝 c) := fun x hx =>
    cauchySeq_tendsto_of_complete ((hcauchy {x} (by simpa using hx) isCompact_singleton).cauchySeq
      (mem_singleton x))
  refine ⟨fun x => limUnder atTop (fun ν => a ν x), fun K hK hKc => ?_⟩
  exact (hcauchy K hK hKc).tendstoUniformlyOn_of_tendsto fun x hx =>
    tendsto_nhds_limUnder (hlim x (hK hx))

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set

theorem solution {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {s : Set X}
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (a : ℕ → X → W) (a' : ℕ → X → X →L[ℝ] W)
    (ha : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (a ν) (a' ν x) s x)
    (hM : ∀ K ⊆ s, IsCompact K → ∃ M : ℝ, ∀ ν, ∀ x ∈ K, ‖a' ν x‖ ≤ M)
    (hint : ∀ K ⊆ interior s, IsCompact K → UniformCauchySeqOn a atTop K) :
    ∃ b : X → W, ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn a b atTop K :=
  exists_tendstoUniformlyOn_of_norm_fderivWithin_le_aux hs hs' a a' ha hM hint
