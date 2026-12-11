-- Prove2me | solution 1 for FRBSplitting.Weak.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:51:52.119983+00:00
-- url     : https://prove2.me/submissions/70551d1e-1971-487e-9510-a3a60af9b7f4

import Definitions.hex_bc.hex_ef.Def_FRBSplitting_Weak_Setting

open Filter TopologicalSpace FRBSplitting.Weak
open scoped Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

private theorem weakSubsequence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (z : ℕ → H) {R : ℝ}
    (hz : ∀ n, ‖z n‖ ≤ R) :
    ∃ x : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v : H, Tendsto (fun n => ⟪z (φ n), v⟫) atTop (𝓝 ⟪x, v⟫) := by
  let K := (Submodule.span ℝ (Set.range z)).topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace K := hK.completeSpace_coe
  let : SeparableSpace K :=
    ((Set.countable_range z).isSeparable.span (R := ℝ)).closure.separableSpace
  let w (n : ℕ) : K := ⟨z n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  let f (n : ℕ) : WeakDual ℝ K := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K (w n))
  obtain ⟨l, _, φ, hφ, hl⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) R)
      (x := f) (fun n => by
        change dist (InnerProductSpace.toDual ℝ K (w n)) 0 ≤ R
        simpa [dist_zero_right] using hz n)
  let x : K := (InnerProductSpace.toDual ℝ K).symm (WeakDual.toStrongDual l)
  refine ⟨x, φ, hφ, fun v => ?_⟩
  let vK := K.orthogonalProjectionOnto v
  have h := ((WeakDual.eval_continuous vK).tendsto l).comp hl
  have hlimit : ⟪x, vK⟫ = l vK := by
    change (InnerProductSpace.toDual ℝ K x) vK = _
    simp [x]
  change Tendsto (fun n => ⟪(w (φ n) : H), v⟫) atTop (𝓝 ⟪(x : H), v⟫)
  simp only [← K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change Tendsto (fun n => ⟪w (φ n), vK⟫) atTop (𝓝 ⟪x, vK⟫)
  rw [hlimit]
  exact h

/-- Lemma 2.2 of Malitsky and Tam, with weak convergence expressed by inner products. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (z : ℕ → H) (hz : Bornology.IsBounded (Set.range z))
    (hlim : ∀ p : H, IsWeakClusterPt z p →
      ∃ l : ℝ, Filter.Tendsto (fun k => ‖z k - p‖) Filter.atTop (nhds l)) :
    ∃ p : H, IsWeakLimit z p := by
  obtain ⟨R, hR⟩ := hz.exists_norm_le
  have hzR (n : ℕ) : ‖z n‖ ≤ R := hR (z n) ⟨n, rfl⟩
  obtain ⟨x, φ, hφ, hx⟩ := weakSubsequence z hzR
  obtain ⟨rx, hrx⟩ := hlim x ⟨φ, hφ, hx⟩
  refine ⟨x, fun v => ?_⟩
  by_contra hn
  rw [Filter.tendsto_def] at hn
  push Not at hn
  obtain ⟨U, hU, hbad⟩ := hn
  have hfreq : ∃ᶠ n in atTop, ⟪z n, v⟫ ∉ U := by
    change ¬ (∀ᶠ n in atTop, ⟪z n, v⟫ ∈ U) at hbad
    simpa only [Filter.Frequently, not_not] using hbad
  obtain ⟨ψ, hψ, hψU⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨y, θ, hθ, hy⟩ := weakSubsequence (z ∘ ψ) (fun n => hzR (ψ n))
  have hmono : StrictMono (ψ ∘ θ) := hψ.comp hθ
  obtain ⟨ry, hry⟩ := hlim y ⟨ψ ∘ θ, hmono, hy⟩
  have hid (w : H) : ⟪w, x - y⟫ =
      (‖w - y‖ ^ 2 - ‖w - x‖ ^ 2 + ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := by
    rw [inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
    ring
  have ht : Tendsto (fun n => ⟪z n, x - y⟫) atTop
      (𝓝 ((ry ^ 2 - rx ^ 2 + ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2)) := by
    simpa only [hid] using
      ((((hry.pow 2).sub (hrx.pow 2)).add_const (‖x‖ ^ 2)).sub_const (‖y‖ ^ 2)).div_const 2
  have he := (tendsto_nhds_unique (hx (x - y)) (ht.comp hφ.tendsto_atTop)).trans
    (tendsto_nhds_unique (hy (x - y)) (ht.comp hmono.tendsto_atTop)).symm
  have hxy : x = y := by
    have hz0 : ⟪x - y, x - y⟫ = 0 := by rw [inner_sub_left, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz0)
  subst y
  obtain ⟨n, hnU⟩ := ((hy v).eventually_mem hU).exists
  exact hψU (θ n) hnU
