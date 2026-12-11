-- Prove2me | solution 1 for EntFluctCDS.GreenKubo.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:59:59.715264+00:00
-- url     : https://prove2.me/submissions/4e2a8052-4394-458e-a5af-bceeccdab404

import Mathlib
import Definitions.hex_b7.hex_2e.Def_EntFluctCDS_GreenKubo_Family

noncomputable section

open scoped BigOperators
open Filter Topology Set Asymptotics

namespace EntFluctCDS.GreenKubo

variable {N : ℕ}

/-- Point obtained from `y` by replacing the first `m` coordinates by those of `x`. -/
private def mixPt (x y : Fin N → ℝ) (m : ℕ) : Fin N → ℝ :=
  fun i => if i.val < m then x i else y i

private lemma mixPt_zero (x y : Fin N → ℝ) : mixPt x y 0 = y := by
  funext i; simp [mixPt]

private lemma mixPt_N (x y : Fin N → ℝ) : mixPt x y N = x := by
  funext i; simp [mixPt, i.isLt]

private lemma mixPt_succ {m : ℕ} (hm : m < N) (x y : Fin N → ℝ) :
    mixPt x y (m + 1) = mixPt x y m + Pi.single ⟨m, hm⟩ (x ⟨m, hm⟩ - y ⟨m, hm⟩) := by
  funext i
  by_cases hi : i = ⟨m, hm⟩
  · subst hi; simp [mixPt, Pi.add_apply]
  · have hne : i.val ≠ m := fun hval => hi (Fin.ext hval)
    by_cases hlt : i.val < m
    · simp [mixPt, hlt, Nat.lt_succ_of_lt hlt, hi, Pi.add_apply]
    · have hnot : ¬ i.val < m + 1 := by omega
      simp [mixPt, hlt, hnot, hi, Pi.add_apply]

private lemma norm_mixPt_sub_le (x y : Fin N → ℝ) (m : ℕ) :
    ‖mixPt x y m - y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i.val < m
  · have h1 : (mixPt x y m - y) i = (x - y) i := by simp [mixPt, hi, Pi.sub_apply]
    rw [h1]; exact norm_le_pi_norm _ i
  · have h1 : (mixPt x y m - y) i = 0 := by simp [mixPt, hi, Pi.sub_apply]
    rw [h1]; simp [norm_nonneg]

/-- 1D MVT bound: if `φ` is continuous on `uIcc 0 h`, differentiable inside with
`|deriv φ t - c| ≤ ε`, and `h ≠ 0`, then `|φ h - φ 0 - c*h| ≤ ε*|h|`. -/
private lemma mvt_bound {φ : ℝ → ℝ} {c ε h : ℝ}
    (hcont : ContinuousOn φ (Set.uIcc 0 h))
    (hdiff : ∀ t ∈ Set.uIoo 0 h, HasDerivAt φ (deriv φ t) t)
    (hnear : ∀ t ∈ Set.uIoo 0 h, |deriv φ t - c| ≤ ε) :
    |φ h - φ 0 - c * h| ≤ ε * |h| := by
  by_cases hh : h = 0
  · simp [hh]
    -- φ 0 - φ 0 - c*0 = 0 ≤ ε*0 needs ε ≥ 0? ε*|0| = 0, |0| ≤ 0 holds
  · -- ψ t = φ t - c t
    set ψ : ℝ → ℝ := fun t => φ t - c * t with hψ
    have hψcont : ContinuousOn ψ (Set.uIcc 0 h) :=
      hcont.sub (continuousOn_const.mul continuousOn_id)
    have hψdiff : DifferentiableOn ℝ ψ (Set.uIoo 0 h) := by
      intro t ht
      have h1 : HasDerivAt φ (deriv φ t) t := hdiff t ht
      have h2 : HasDerivAt (fun s : ℝ => c * s) c t := hasDerivAt_const_mul c
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    have hψderiv : ∀ t ∈ Set.uIoo 0 h, deriv ψ t = deriv φ t - c := by
      intro t ht
      have h1 : HasDerivAt φ (deriv φ t) t := hdiff t ht
      have h2 : HasDerivAt (fun s : ℝ => c * s) c t := hasDerivAt_const_mul c
      exact (h1.sub h2).deriv
    -- Cases on sign of h
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · -- h < 0: interval [h,0]
      have hsub : Set.uIcc 0 h = Set.Icc h 0 := by
        rw [Set.uIcc_of_ge (le_of_lt hneg)]
      have hsub2 : Set.uIoo 0 h = Set.Ioo h 0 := by
        rw [Set.uIoo_of_ge (le_of_lt hneg)]
      obtain ⟨t, ht, hderiv⟩ := exists_deriv_eq_slope ψ hneg
        (by rwa [hsub] at hψcont) (by rw [← hsub2]; exact hψdiff)
      have ht' : t ∈ Set.uIoo 0 h := by rw [hsub2]; exact ht
      have hbound := hnear t ht'
      rw [hψderiv t ht'] at hderiv
      -- hderiv : deriv φ t - c = (ψ 0 - ψ h)/(0 - h)
      have hψ0 : ψ 0 = φ 0 := by simp [hψ]
      have hψh : ψ h = φ h - c * h := rfl
      rw [hψ0, hψh] at hderiv
      have h2 : (φ 0 - (φ h - c * h)) / (0 - h) = deriv φ t - c := hderiv.symm
      have h3 : φ h - φ 0 - c * h = (deriv φ t - c) * h := by
        have hh0 : (0:ℝ) - h ≠ 0 := sub_ne_zero.mpr (ne_of_lt hneg).symm
        have h2' : φ 0 - (φ h - c * h) = (0 - h) * (deriv φ t - c) := by
          rw [← h2]; field_simp
        linear_combination -h2'
      rw [h3, abs_mul]
      exact mul_le_mul_of_nonneg_right hbound (abs_nonneg h)
    · -- h > 0
      have hsub : Set.uIcc 0 h = Set.Icc 0 h := Set.uIcc_of_le (le_of_lt hpos)
      have hsub2 : Set.uIoo 0 h = Set.Ioo 0 h := Set.uIoo_of_le (le_of_lt hpos)
      obtain ⟨t, ht, hderiv⟩ := exists_deriv_eq_slope ψ hpos
        (by rwa [hsub] at hψcont) (by rw [← hsub2]; exact hψdiff)
      have ht' : t ∈ Set.uIoo 0 h := by rw [hsub2]; exact ht
      have hbound := hnear t ht'
      rw [hψderiv t ht'] at hderiv
      have hψ0 : ψ 0 = φ 0 := by simp [hψ]
      have hψh : ψ h = φ h - c * h := rfl
      rw [hψ0, hψh] at hderiv
      have h3 : φ h - φ 0 - c * h = (deriv φ t - c) * h := by
        have hh0 : h ≠ 0 := ne_of_gt hpos
        field_simp at hderiv ⊢; linarith [hderiv]
      rw [h3, abs_mul]
      exact mul_le_mul_of_nonneg_right hbound (abs_nonneg h)

/-- Candidate derivative for `g : (Fin N → ℝ) → ℝ` from coordinate partials. -/
private noncomputable def cand (dg : Fin N → (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i, (dg i x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i)

private lemma cand_apply (dg : Fin N → (Fin N → ℝ) → ℝ) (x v : Fin N → ℝ) :
    cand dg x v = ∑ i, dg i x * v i := by
  simp [cand]

/-- **Key lemma.** If `g` has, at every point of an open set `U`, a derivative
along every coordinate line given by `dg i ·`, with each `dg i` continuous on
`U`, then `g` is differentiable at each point of `U` with derivative `cand dg x`. -/
private lemma hasFDerivAt_of_coord {g : (Fin N → ℝ) → ℝ}
    {dg : Fin N → (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)} (hUopen : IsOpen U)
    (hderiv : ∀ y ∈ U, ∀ i, HasDerivAt (fun h : ℝ => g (y + Pi.single i h)) (dg i y) 0)
    (hcont : ∀ i, ContinuousOn (dg i) U)
    {x : Fin N → ℝ} (hx : x ∈ U) :
    HasFDerivAt g (cand dg x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / (2 * (N + 1 : ℝ)) with hε'def
  have hN1 : (0:ℝ) < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hε'pos : 0 < ε' := by rw [hε'def]; positivity
  have hε'nn : 0 ≤ ε' := hε'pos.le
  have hcontAt : ∀ i, ContinuousAt (dg i) x :=
    fun i => (hcont i).continuousAt (IsOpen.mem_nhds hUopen hx)
  have hclose : ∀ᶠ y in 𝓝 x, ∀ i, |dg i y - dg i x| ≤ ε' := by
    have hi : ∀ i : Fin N, ∀ᶠ y in 𝓝 x, |dg i y - dg i x| ≤ ε' := by
      intro i
      have h := (hcontAt i).eventually (Metric.closedBall_mem_nhds (dg i x) hε'pos)
      filter_upwards [h] with y hy
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hy
    have h2 := (eventually_all_finset Finset.univ).2 (fun i _ => hi i)
    filter_upwards [h2] with y hy i
    exact hy i (Finset.mem_univ i)
  have hV : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, |dg i y - dg i x| ≤ ε' := by
    filter_upwards [IsOpen.mem_nhds hUopen hx, hclose] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hV
  -- small displacements
  have hsmall : ∀ᶠ v in 𝓝 (0 : Fin N → ℝ), ‖v‖ < δ := by
    have h := Metric.ball_mem_nhds (0 : Fin N → ℝ) hδpos
    filter_upwards [h] with v hv
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  filter_upwards [hsmall] with v hvδ
  -- abbreviations
  set xv : Fin N → ℝ := x + v with hxv
  -- T k
  set T : ℕ → ℝ := fun k => if h : k < N then dg ⟨k, h⟩ x * v ⟨k, h⟩ else 0 with hT
  -- segment points are in the ball
  have hseg : ∀ (m : ℕ) (hm : m < N) (s : ℝ), s ∈ Set.uIcc 0 (v ⟨m, hm⟩) →
      mixPt xv x m + Pi.single ⟨m, hm⟩ s ∈ Metric.ball x δ := by
    intro m hm s hs
    have hsabs : |s| ≤ |v ⟨m, hm⟩| := by
      rcases le_total (0:ℝ) (v ⟨m, hm⟩) with hle | hle
      · have h1 : (0:ℝ) ≤ s := by
          have := hs.1; rw [min_eq_left hle] at this; exact this
        have h2 : s ≤ v ⟨m, hm⟩ := by
          have := hs.2; rw [max_eq_right hle] at this; exact this
        rw [abs_of_nonneg h1, abs_of_nonneg hle]; exact h2
      · have h1 : v ⟨m, hm⟩ ≤ s := by
          have := hs.1; rw [min_eq_right hle] at this; exact this
        have h2 : s ≤ 0 := by
          have := hs.2; rw [max_eq_left hle] at this; exact this
        rw [abs_of_nonpos h2, abs_of_nonpos hle]; linarith
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖mixPt xv x m + Pi.single ⟨m, hm⟩ s - x‖ ≤ ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      rw [Real.norm_eq_abs]
      by_cases hj : j.val < m
      · have hji : j ≠ ⟨m, hm⟩ := by
          intro hje; subst hje; simp at hj
        have e1 : ((mixPt xv x m + Pi.single (⟨m, hm⟩ : Fin N) s - x : Fin N → ℝ) j) = v j := by
          simp [mixPt, hj, hji, Pi.add_apply, Pi.sub_apply, Pi.single_apply, hxv]
        rw [e1]
        have := norm_le_pi_norm v j
        rwa [Real.norm_eq_abs] at this
      · by_cases hje : j = ⟨m, hm⟩
        · subst hje
          have e1 : ((mixPt xv x m + Pi.single (⟨m, hm⟩ : Fin N) s - x : Fin N → ℝ) (⟨m, hm⟩ : Fin N)) = s := by
            have hnot : ¬ (⟨m, hm⟩ : Fin N).val < m := by simp
            simp [mixPt, hnot, Pi.add_apply, Pi.sub_apply, Pi.single_apply, hxv]
          rw [e1]
          calc |s| ≤ |v ⟨m, hm⟩| := hsabs
            _ ≤ ‖v‖ := by
                  have := norm_le_pi_norm v ⟨m, hm⟩
                  rwa [Real.norm_eq_abs] at this
        · have e1 : ((mixPt xv x m + Pi.single (⟨m, hm⟩ : Fin N) s - x : Fin N → ℝ) j) = 0 := by
            simp [mixPt, hj, hje, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
          rw [e1]; simp [norm_nonneg]
    exact lt_of_le_of_lt hle hvδ
  have hmixball : ∀ m : ℕ, mixPt xv x m ∈ Metric.ball x δ := by
    intro m
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖mixPt xv x m - x‖ ≤ ‖xv - x‖ := norm_mixPt_sub_le xv x m
    have h2 : xv - x = v := by simp [hxv]
    rw [h2] at h1
    exact lt_of_le_of_lt h1 hvδ
  -- induction over steps
  have hT : ∀ k (h : k < N), T k = dg ⟨k, h⟩ x * v ⟨k, h⟩ := by
    intro k h; simp [hT, h]
  have hind : ∀ m : ℕ, m ≤ N →
      |g (mixPt xv x m) - g x - (∑ k ∈ Finset.range m, T k)| ≤ (m : ℝ) * ε' * ‖v‖ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [mixPt_zero]
    | succ m ih =>
      intro hmN
      have hm : m < N := by omega
      have ih' := ih (by omega)
      -- step mvt bound
      set i : Fin N := ⟨m, hm⟩ with hi
      set y0 : Fin N → ℝ := mixPt xv x m with hy0
      set φ : ℝ → ℝ := fun s => g (y0 + Pi.single i s) with hφ
      have hpt : ∀ s ∈ Set.uIcc 0 (v i), y0 + Pi.single i s ∈ U ∧
          ∀ j, |dg j (y0 + Pi.single i s) - dg j x| ≤ ε' := by
        intro s hs
        have hmem := hseg m hm s hs
        exact hδball hmem
      have hφderiv : ∀ s ∈ Set.uIcc 0 (v i), HasDerivAt φ (dg i (y0 + Pi.single i s)) s := by
        intro s hs
        have hUmem : y0 + Pi.single i s ∈ U := (hpt s hs).1
        have h1 := hderiv (y0 + Pi.single i s) hUmem i
        have heq : φ = (fun h => g (y0 + Pi.single i s + Pi.single i h)) ∘ (fun t => t - s) := by
          funext t
          simp only [Function.comp_apply]
          congr 1
          have hsingle : (Pi.single (i : Fin N) s : Fin N → ℝ) + Pi.single (i : Fin N) (t - s) = Pi.single (i : Fin N) t := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [Pi.single_apply, Pi.add_apply]
            · simp [Pi.single_apply, Pi.add_apply, hj]
          have : y0 + Pi.single (i : Fin N) s + Pi.single (i : Fin N) (t - s) = y0 + Pi.single (i : Fin N) t := by
            rw [← hsingle]; abel
          rw [this]
        rw [heq]
        have h2 : HasDerivAt (fun t : ℝ => t - s) 1 s := by
          simpa using (hasDerivAt_id s).sub_const s
        have h3 : HasDerivAt ((fun h => g (y0 + Pi.single i s + Pi.single i h)) ∘ (fun t : ℝ => t - s))
            (dg i (y0 + Pi.single i s)) s := by
          have hcomp := HasDerivAt.comp_of_eq s h1 h2 (by simp)
          simpa using hcomp
        simpa using h3
      have hφcont : ContinuousOn φ (Set.uIcc 0 (v i)) := by
        intro s hs
        exact (hφderiv s hs).continuousAt.continuousWithinAt
      have hφdiff : ∀ s ∈ Set.uIoo 0 (v i), HasDerivAt φ (deriv φ s) s := by
        intro s hs
        have hs' : s ∈ Set.uIcc 0 (v i) := Set.uIoo_subset_uIcc_self hs
        have hder := (hφderiv s hs').deriv
        rw [hder]
        exact hφderiv s hs'
      have hφnear : ∀ s ∈ Set.uIoo 0 (v i), |deriv φ s - dg i x| ≤ ε' := by
        intro s hs
        have hs' : s ∈ Set.uIcc 0 (v i) := Set.uIoo_subset_uIcc_self hs
        rw [(hφderiv s hs').deriv]
        exact (hpt s hs').2 i
      have hstep := mvt_bound hφcont hφdiff hφnear (c := dg i x) (ε := ε') (h := v i)
      -- φ (v i) = g (mixPt xv x (m+1)), φ 0 = g y0
      have hφvi : φ (v i) = g (mixPt xv x (m + 1)) := by
        have e1 : y0 + Pi.single i (v i) = mixPt xv x (m + 1) := by
          rw [mixPt_succ hm xv x]
          funext j
          by_cases hj : j = i
          · subst hj
            have hxvj : xv i = x i + v i := by simp [hxv, Pi.add_apply]
            have hmix : mixPt xv x m i = x i := by
              simp only [mixPt]
              rw [if_neg (by simp [hi] : ¬ i.val < m)]
            have hy0i : y0 i = x i := hmix
            simp only [Pi.add_apply, Pi.single_apply, if_pos rfl]
            rw [hy0i, hxvj]
            have hic : (i : Fin N) = ⟨m, hm⟩ := hi
            simp only [hic, ↓reduceIte]
            have hmix' : mixPt xv x m ⟨m, hm⟩ = x ⟨m, hm⟩ := by
              have := hmix; rwa [hic] at this
            rw [hmix']; ring
          · have hmix2 : mixPt xv x m j = y0 j := rfl
            simp only [Pi.add_apply, Pi.single_apply, if_neg hj, add_zero]
            have hj2 : j ≠ ⟨m, hm⟩ := by rwa [hi] at hj
            simp [hj2, hmix2]
        show g (y0 + Pi.single i (v i)) = g (mixPt xv x (m + 1))
        rw [e1]
      have hφ0 : φ 0 = g y0 := by simp [hφ]
      rw [hφvi, hφ0] at hstep
      -- T m = dg i x * v i
      have hTm : T m = dg i x * v i := hT m hm
      have hsum : (∑ k ∈ Finset.range (m + 1), T k) = (∑ k ∈ Finset.range m, T k) + T m :=
        Finset.sum_range_succ _ _
      have hvi : |v i| ≤ ‖v‖ := by
        have := norm_le_pi_norm v i
        rwa [Real.norm_eq_abs] at this
      -- combine
      have e2 : g (mixPt xv x (m + 1)) - g x - (∑ k ∈ Finset.range (m + 1), T k)
          = (g (mixPt xv x (m + 1)) - g y0 - dg i x * v i)
            + (g y0 - g x - (∑ k ∈ Finset.range m, T k)) := by
        rw [hsum, hTm]; ring
      rw [e2]
      calc |_ + _| ≤ |g (mixPt xv x (m + 1)) - g y0 - dg i x * v i|
              + |g y0 - g x - (∑ k ∈ Finset.range m, T k)| := abs_add_le _ _
        _ ≤ ε' * |v i| + (m : ℝ) * ε' * ‖v‖ := add_le_add hstep ih'
        _ ≤ ε' * ‖v‖ + (m : ℝ) * ε' * ‖v‖ := by
            have := mul_le_mul_of_nonneg_left hvi hε'nn
            linarith [this]
        _ = ((m + 1 : ℕ) : ℝ) * ε' * ‖v‖ := by push_cast; ring
  have hfinal := hind N le_rfl
  rw [mixPt_N] at hfinal
  -- sum_range N T = cand dg x v
  have hsumN : (∑ k ∈ Finset.range N, T k) = cand dg x v := by
    rw [cand_apply]
    have h1 : ∀ i : Fin N, dg i x * v i = T i.val := by
      intro i
      rw [hT i.val i.isLt]
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    have h2 : (∑ i : Fin N, T i.val) = ∑ k ∈ Finset.range N, T k := by
      have := Fin.sum_univ_eq_sum_range T N
      exact this
    rw [h2]
  rw [hsumN] at hfinal
  -- goal: ‖g (x+v) - g x - cand dg x v‖ ≤ ε * ‖v‖  (note hxv : xv = x+v)
  have hgoal_eq : g (x + v) - g x - cand dg x v = g xv - g x - (∑ k ∈ Finset.range N, T k) := by
    rw [hsumN, hxv]
  rw [hgoal_eq, Real.norm_eq_abs]
  calc |g xv - g x - (∑ k ∈ Finset.range N, T k)|
      ≤ (N : ℝ) * ε' * ‖v‖ := by rwa [hsumN]
    _ ≤ ε * ‖v‖ := by
        have hNnn : (0:ℝ) ≤ (N : ℝ) := by positivity
        have hN1' : (N : ℝ) < (N : ℝ) + 1 := by linarith
        have h1 : (N : ℝ) * ε' ≤ ε := by
          have hpos : (0:ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          have h2 : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) = ε * ((N : ℝ) / (2 * ((N : ℝ) + 1))) := by ring
          rw [hε'def, h2]
          have h3 : (N : ℝ) / (2 * ((N : ℝ) + 1)) ≤ 1 := by
            rw [div_le_one hpos]
            have : (0:ℝ) ≤ (N : ℝ) := by positivity
            linarith
          calc ε * ((N : ℝ) / (2 * ((N : ℝ) + 1))) ≤ ε * 1 :=
                mul_le_mul_of_nonneg_left h3 hε.le
            _ = ε := mul_one ε
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Helper: derivative of `h ↦ -f (-h)` at `0` equals derivative of `f` at `0`,
when `f` is differentiable at `0`. -/
private lemma hasDerivAt_neg_comp {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0) :
    HasDerivAt (fun h => - f (-h)) c 0 := by
  have h1 : HasDerivAt (fun h : ℝ => -h) (-1 : ℝ) 0 := by
    simpa using hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)
  have h2 := HasDerivAt.comp_of_eq (0 : ℝ) hf h1 (by simp)
  have h3 : HasDerivAt (fun h => - (f ∘ (fun h : ℝ => -h)) h) (-(c * -1)) 0 := h2.neg
  simpa [Function.comp_def] using h3

/-- Pointwise algebra helper: `(X - Y) + Pi.single j (-h) = X - (Y + Pi.single j h)`. -/
private lemma sub_single (X Y : Fin N → ℝ) (j : Fin N) (h : ℝ) :
    (X - Y) + Pi.single j (-h) = X - (Y + Pi.single j h) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [Pi.single_apply, Pi.add_apply, Pi.sub_apply]; ring
  · simp [Pi.single_apply, Pi.add_apply, Pi.sub_apply, hi]

/-- Continuity of a coordinate line. -/
private lemma cont_single (j : Fin N) :
    Continuous (fun h : ℝ => Pi.single j h : ℝ → (Fin N → ℝ)) := by
  exact continuous_pi (fun i => by
    by_cases hi : i = j
    · subst hi; simpa only [Pi.single_apply, ↓reduceIte] using
        (continuous_id' : Continuous (fun x : ℝ => x))
    · simp only [Pi.single_apply, if_neg hi]
      exact continuous_const)

/-- Eventual membership of a coordinate line through a point of `O`. -/
private lemma ev_mem_O {O : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hopen : IsOpen O)
    {X Y : Fin N → ℝ} (hp : (X, Y) ∈ O) (j : Fin N) :
    ∀ᶠ h in 𝓝 (0 : ℝ), (X, Y + Pi.single j h) ∈ O := by
  have hcont : Continuous (fun h : ℝ => ((X, Y + Pi.single j h) : (Fin N → ℝ) × (Fin N → ℝ))) :=
    continuous_const.prodMk (continuous_const.add (cont_single j))
  have hAt := hcont.continuousAt (x := (0 : ℝ))
  have hmem : ∀ᶠ p in 𝓝 ((fun h : ℝ => ((X, Y + Pi.single j h) : (Fin N → ℝ) × (Fin N → ℝ))) 0),
      p ∈ O := by
    have h0 : (fun h : ℝ => ((X, Y + Pi.single j h) : (Fin N → ℝ) × (Fin N → ℝ))) 0 = (X, Y) := by
      simp
    rw [h0]
    exact hopen.mem_nhds hp
  exact hAt.eventually hmem

/-- First symmetry identity (needs both points in `O`). -/
private lemma symm_partialY {a : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    {O : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hopen : IsOpen O)
    (hsym : ∀ p ∈ O, a p.1 p.2 = a p.1 (p.1 - p.2))
    (hderivY : ∀ p ∈ O, ∀ i, HasDerivAt (fun h : ℝ => a p.1 (p.2 + Pi.single i h))
      (partialY a i p.1 p.2) 0)
    {X Y : Fin N → ℝ} (hp : (X, Y) ∈ O) (hp' : (X, X - Y) ∈ O) (j : Fin N) :
    partialY a j X Y = - partialY a j X (X - Y) := by
  have hev : (fun h : ℝ => a X (Y + Pi.single j h))
      =ᶠ[𝓝 0] (fun h : ℝ => a X ((X - Y) + Pi.single j (-h))) := by
    filter_upwards [ev_mem_O hopen hp j] with h hh
    have h1 : a X (Y + Pi.single j h) = a X (X - (Y + Pi.single j h)) :=
      hsym (X, Y + Pi.single j h) hh
    have h2 : X - (Y + Pi.single j h) = (X - Y) + Pi.single j (-h) := (sub_single X Y j h).symm
    rw [h1, h2]
  have hderiv_eq : deriv (fun h : ℝ => a X (Y + Pi.single j h)) 0
      = deriv (fun h : ℝ => a X ((X - Y) + Pi.single j (-h))) 0 :=
    hev.deriv_eq
  have hinner : deriv (fun h : ℝ => a X (Y + Pi.single j h)) 0 = partialY a j X Y := rfl
  have houter := hderivY (X, X - Y) hp' j
  -- houter : HasDerivAt (fun h => a X ((X-Y) + Pi.single j h)) (partialY a j X (X-Y)) 0
  have hcomp := hasDerivAt_neg_comp houter
  -- hcomp : HasDerivAt (fun h => - a X ((X-Y) + Pi.single j (-h))) (partialY ...) 0
  -- hence deriv of (fun h => a X ((X-Y)+single (-h))) at 0 = - partialY ...
  have hderiv_neg : deriv (fun h : ℝ => a X ((X - Y) + Pi.single j (-h))) 0
      = - partialY a j X (X - Y) := by
    have h1 : HasDerivAt (fun h : ℝ => a X ((X - Y) + Pi.single j (-h)))
        (- partialY a j X (X - Y)) 0 := by
      have hneg : HasDerivAt (fun h : ℝ => - - a X ((X - Y) + Pi.single j (-h)))
          (- partialY a j X (X - Y)) 0 := hcomp.neg
      simpa using hneg
    exact h1.deriv
  rw [hinner, hderiv_neg] at hderiv_eq
  exact hderiv_eq

/-- Pair candidate derivative. -/
private noncomputable def candPair {N : ℕ}
    (dX dY : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ :=
  (∑ i, (dX i p) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _))) +
  (∑ i, (dY i p) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _)))

private lemma candPair_apply {N : ℕ}
    (dX dY : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ)
    (p v : (Fin N → ℝ) × (Fin N → ℝ)) :
    candPair dX dY p v = (∑ i, dX i p * v.1 i) + ∑ i, dY i p * v.2 i := by
  simp only [candPair, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul]


/-- One-coordinate-line increment bound, abstract form. `φ` is a function on `ℝ`
with derivative `dφ` along the line; on the segment `uIcc 0 h` the points lie in
the good set where `|dφ - c| ≤ ε'`. -/
private lemma line_bound {φ : ℝ → ℝ} {dφ : ℝ → ℝ} {c ε' h : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc 0 h, HasDerivAt φ (dφ t) t)
    (hbound : ∀ t ∈ Set.uIcc 0 h, |dφ t - c| ≤ ε') :
    |φ h - φ 0 - c * h| ≤ ε' * |h| := by
  apply mvt_bound
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Set.uIcc 0 h := Set.uIoo_subset_uIcc_self ht
    rw [(hderiv t ht').deriv]
    exact hderiv t ht'
  · intro t ht
    have ht' : t ∈ Set.uIcc 0 h := Set.uIoo_subset_uIcc_self ht
    rw [(hderiv t ht').deriv]
    exact hbound t ht'

/-- Pair differentiability from both blocks of continuous coordinate partials.
Proof: write `F(p) - F(p₀) - candPair (p - p₀)` as
`(F(p.1,p.2) - F(p.1,p₀.2) - ∑ dY p₀ (p.2-p₀.2)) + (F(p.1,p₀.2) - F(p₀) - ∑ dX p₀ (p.1-p₀.1))`
and bound each bracket by the slice lemma applied at the frozen other variable,
using continuity of the slice partials jointly in `p` to get uniformity for `p`
near `p₀` (the frozen slice's partials at `(p.1, ·)` are close to those at `p₀`
because `(p.1, y)` is near `p₀` for `y` near `p₀.2` in the telescoping segments).
The formal proof repeats the `hasFDerivAt_of_coord` argument with `2N` steps;
we implement it by induction over the `2N` encoded coordinates. -/
private lemma hasFDerivAt_pair {N : ℕ} {F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ}
    {dX dY : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ}
    {U : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hUopen : IsOpen U)
    (hderivX : ∀ p ∈ U, ∀ i, HasDerivAt (fun h : ℝ => F (p.1 + Pi.single i h, p.2)) (dX i p) 0)
    (hderivY : ∀ p ∈ U, ∀ i, HasDerivAt (fun h : ℝ => F (p.1, p.2 + Pi.single i h)) (dY i p) 0)
    (hcontX : ∀ i, ContinuousOn (dX i) U)
    (hcontY : ∀ i, ContinuousOn (dY i) U)
    {p₀ : (Fin N → ℝ) × (Fin N → ℝ)} (hp₀ : p₀ ∈ U) :
    HasFDerivAt F (candPair dX dY p₀) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / (4 * (N + 1 : ℝ)) with hε'def
  have hN1 : (0:ℝ) < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hε'pos : 0 < ε' := by rw [hε'def]; positivity
  have hε'nn : 0 ≤ ε' := hε'pos.le
  have hcontAtX : ∀ i, ContinuousAt (dX i) p₀ :=
    fun i => (hcontX i).continuousAt (hUopen.mem_nhds hp₀)
  have hcontAtY : ∀ i, ContinuousAt (dY i) p₀ :=
    fun i => (hcontY i).continuousAt (hUopen.mem_nhds hp₀)
  have hcloseX : ∀ᶠ p in 𝓝 p₀, ∀ i, |dX i p - dX i p₀| ≤ ε' := by
    have hi : ∀ i : Fin N, ∀ᶠ p in 𝓝 p₀, |dX i p - dX i p₀| ≤ ε' := by
      intro i
      have h := (hcontAtX i).eventually (Metric.closedBall_mem_nhds (dX i p₀) hε'pos)
      filter_upwards [h] with p hp
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hp
    have h2 := (eventually_all_finset Finset.univ).2 (fun i _ => hi i)
    filter_upwards [h2] with p hp i
    exact hp i (Finset.mem_univ i)
  have hcloseY : ∀ᶠ p in 𝓝 p₀, ∀ i, |dY i p - dY i p₀| ≤ ε' := by
    have hi : ∀ i : Fin N, ∀ᶠ p in 𝓝 p₀, |dY i p - dY i p₀| ≤ ε' := by
      intro i
      have h := (hcontAtY i).eventually (Metric.closedBall_mem_nhds (dY i p₀) hε'pos)
      filter_upwards [h] with p hp
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hp
    have h2 := (eventually_all_finset Finset.univ).2 (fun i _ => hi i)
    filter_upwards [h2] with p hp i
    exact hp i (Finset.mem_univ i)
  have hV : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ (∀ i, |dX i p - dX i p₀| ≤ ε') ∧ ∀ i, |dY i p - dY i p₀| ≤ ε' := by
    filter_upwards [hUopen.mem_nhds hp₀, hcloseX, hcloseY] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hV
  have hsmall : ∀ᶠ v in 𝓝 (0 : (Fin N → ℝ) × (Fin N → ℝ)), ‖v‖ < δ := by
    have h := Metric.ball_mem_nhds (0 : (Fin N → ℝ) × (Fin N → ℝ)) hδpos
    filter_upwards [h] with v hv
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  filter_upwards [hsmall] with v hvδ
  set pv : (Fin N → ℝ) × (Fin N → ℝ) := p₀ + v with hpv
  have hpv1 : pv.1 = p₀.1 + v.1 := rfl
  have hpv2 : pv.2 = p₀.2 + v.2 := rfl
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  -- Intermediate points: (mixPt pv.1 p₀.1 m, mixPt pv.2 p₀.2 n) ∈ ball p₀ δ
  have hmid : ∀ m n : ℕ, (mixPt pv.1 p₀.1 m, mixPt pv.2 p₀.2 n) ∈ Metric.ball p₀ δ := by
    intro m n
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    have e2 : ‖mixPt pv.2 p₀.2 n - p₀.2‖ ≤ ‖v.2‖ := by
      have h := norm_mixPt_sub_le pv.2 p₀.2 n
      have h2 : pv.2 - p₀.2 = v.2 := by simp [hpv2]
      rwa [h2] at h
    have e1' : ‖mixPt pv.1 p₀.1 m - p₀.1‖ ≤ ‖v.1‖ := by
      have h := norm_mixPt_sub_le pv.1 p₀.1 m
      have h2 : pv.1 - p₀.1 = v.1 := by simp [hpv1]
      rwa [h2] at h
    have hmax : max ‖mixPt pv.1 p₀.1 m - p₀.1‖ ‖mixPt pv.2 p₀.2 n - p₀.2‖ ≤ ‖v‖ :=
      max_le (le_trans e1' hv1) (le_trans e2 hv2)
    exact lt_of_le_of_lt hmax hvδ
  -- Slice bound helper (inline): for a coordinate step in X at frozen second component.
  -- We prove the two block estimates by induction, mirroring hasFDerivAt_of_coord.
  -- Block A (Y-steps at frozen X = pv.1): from (pv.1, p₀.2) to pv=(pv.1,pv.2)
  -- Block B (X-steps at frozen Y = p₀.2): from p₀ to (pv.1, p₀.2)
  -- To keep code manageable, prove a combined statement by induction on m+n via a single
  -- "path" function. Here we do the two inductions separately using hasFDerivAt_of_coord applied
  -- to slice functions!:
  -- Slice1: g₁ : (Fin N → ℝ) → ℝ, g₁ y = F (pv.1, y). Its coordinate partials are dY i (pv.1, ·),
  -- continuous on the open slice {y | (pv.1,y) ∈ U}?? pv.1 varies with v -- uniformity issue.
  -- Hence direct telescoping below (not slice application).
  -- Segments in the ball: for Y-steps at fixed X = mixPt pv.1 p₀.1 m, points
  -- (mixPt pv.1 p₀.1 m, mixPt pv.2 p₀.2 n + single i s) with |s| ≤ |v.2 i| are in ball.
  -- We prove Block Y at X = pv.1 (i.e. m = N) and Block X at Y = p₀.2 (n = 0) by induction.
  -- Y-block:
  have hsegY : ∀ (n : ℕ) (hn : n < N) (s : ℝ), s ∈ Set.uIcc 0 (v.2 ⟨n, hn⟩) →
      (pv.1, mixPt pv.2 p₀.2 n + Pi.single ⟨n, hn⟩ s) ∈ Metric.ball p₀ δ := by
    intro n hn s hs
    have hsabs : |s| ≤ |v.2 ⟨n, hn⟩| := by
      rcases le_total (0:ℝ) (v.2 ⟨n, hn⟩) with hle | hle
      · have h1 : (0:ℝ) ≤ s := by
          have := hs.1; rw [min_eq_left hle] at this; exact this
        have h2 : s ≤ v.2 ⟨n, hn⟩ := by
          have := hs.2; rw [max_eq_right hle] at this; exact this
        rw [abs_of_nonneg h1, abs_of_nonneg hle]; exact h2
      · have h1 : v.2 ⟨n, hn⟩ ≤ s := by
          have := hs.1; rw [min_eq_right hle] at this; exact this
        have h2 : s ≤ 0 := by
          have := hs.2; rw [max_eq_left hle] at this; exact this
        rw [abs_of_nonpos h2, abs_of_nonpos hle]; linarith
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    have hle : max ‖pv.1 - p₀.1‖ ‖mixPt pv.2 p₀.2 n + Pi.single ⟨n, hn⟩ s - p₀.2‖ ≤ ‖v‖ := by
      apply max_le
      · have : pv.1 - p₀.1 = v.1 := by simp [hpv1]
        rw [this]; exact hv1
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro jj
        rw [Real.norm_eq_abs]
        by_cases hj : jj.val < n
        · have hji : jj ≠ ⟨n, hn⟩ := by
            intro hje; subst hje; simp at hj
          have e1 : ((mixPt pv.2 p₀.2 n + Pi.single (⟨n, hn⟩ : Fin N) s - p₀.2 : Fin N → ℝ) jj) = v.2 jj := by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hji]
            simp [mixPt, hj, Pi.add_apply, Pi.sub_apply, hpv2]
          rw [e1]
          calc |v.2 jj| ≤ ‖v.2‖ := by
                have := norm_le_pi_norm v.2 jj
                rwa [Real.norm_eq_abs] at this
            _ ≤ ‖v‖ := hv2
        · by_cases hje : jj = ⟨n, hn⟩
          · subst hje
            have e1 : ((mixPt pv.2 p₀.2 n + Pi.single (⟨n, hn⟩ : Fin N) s - p₀.2 : Fin N → ℝ) (⟨n, hn⟩ : Fin N)) = s := by
              have hnot : ¬ (⟨n, hn⟩ : Fin N).val < n := by simp
              simp [mixPt, hnot, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            rw [e1]
            calc |s| ≤ |v.2 ⟨n, hn⟩| := hsabs
              _ ≤ ‖v.2‖ := by
                    have := norm_le_pi_norm v.2 ⟨n, hn⟩
                    rwa [Real.norm_eq_abs] at this
              _ ≤ ‖v‖ := hv2
          · have e1 : ((mixPt pv.2 p₀.2 n + Pi.single (⟨n, hn⟩ : Fin N) s - p₀.2 : Fin N → ℝ) jj) = 0 := by
              simp [mixPt, hj, hje, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            rw [e1]; simp [norm_nonneg]
    exact lt_of_le_of_lt hle hvδ
  have hsegX : ∀ (m : ℕ) (hm : m < N) (s : ℝ), s ∈ Set.uIcc 0 (v.1 ⟨m, hm⟩) →
      (mixPt pv.1 p₀.1 m + Pi.single ⟨m, hm⟩ s, p₀.2) ∈ Metric.ball p₀ δ := by
    intro m hm s hs
    have hsabs : |s| ≤ |v.1 ⟨m, hm⟩| := by
      rcases le_total (0:ℝ) (v.1 ⟨m, hm⟩) with hle | hle
      · have h1 : (0:ℝ) ≤ s := by
          have := hs.1; rw [min_eq_left hle] at this; exact this
        have h2 : s ≤ v.1 ⟨m, hm⟩ := by
          have := hs.2; rw [max_eq_right hle] at this; exact this
        rw [abs_of_nonneg h1, abs_of_nonneg hle]; exact h2
      · have h1 : v.1 ⟨m, hm⟩ ≤ s := by
          have := hs.1; rw [min_eq_right hle] at this; exact this
        have h2 : s ≤ 0 := by
          have := hs.2; rw [max_eq_left hle] at this; exact this
        rw [abs_of_nonpos h2, abs_of_nonpos hle]; linarith
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    have hle : max ‖mixPt pv.1 p₀.1 m + Pi.single ⟨m, hm⟩ s - p₀.1‖ ‖p₀.2 - p₀.2‖ ≤ ‖v‖ := by
      apply max_le
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro jj
        rw [Real.norm_eq_abs]
        by_cases hj : jj.val < m
        · have hji : jj ≠ ⟨m, hm⟩ := by
            intro hje; subst hje; simp at hj
          have e1 : ((mixPt pv.1 p₀.1 m + Pi.single (⟨m, hm⟩ : Fin N) s - p₀.1 : Fin N → ℝ) jj) = v.1 jj := by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hji]
            simp [mixPt, hj, Pi.add_apply, Pi.sub_apply, hpv1]
          rw [e1]
          calc |v.1 jj| ≤ ‖v.1‖ := by
                have := norm_le_pi_norm v.1 jj
                rwa [Real.norm_eq_abs] at this
            _ ≤ ‖v‖ := hv1
        · by_cases hje : jj = ⟨m, hm⟩
          · subst hje
            have e1 : ((mixPt pv.1 p₀.1 m + Pi.single (⟨m, hm⟩ : Fin N) s - p₀.1 : Fin N → ℝ) (⟨m, hm⟩ : Fin N)) = s := by
              have hnot : ¬ (⟨m, hm⟩ : Fin N).val < m := by simp
              simp [mixPt, hnot, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            rw [e1]
            calc |s| ≤ |v.1 ⟨m, hm⟩| := hsabs
              _ ≤ ‖v.1‖ := by
                    have := norm_le_pi_norm v.1 ⟨m, hm⟩
                    rwa [Real.norm_eq_abs] at this
              _ ≤ ‖v‖ := hv1
          · have e1 : ((mixPt pv.1 p₀.1 m + Pi.single (⟨m, hm⟩ : Fin N) s - p₀.1 : Fin N → ℝ) jj) = 0 := by
              simp [mixPt, hj, hje, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            rw [e1]; simp [norm_nonneg]
      · simp [norm_nonneg]
    exact lt_of_le_of_lt hle hvδ
  -- Block X induction: F(mixPt pv.1 p₀.1 m, p₀.2) - F p₀ - ∑_{k<m} dX-term
  set TX : ℕ → ℝ := fun k => if h : k < N then dX ⟨k, h⟩ p₀ * v.1 ⟨k, h⟩ else 0 with hTX
  set TY : ℕ → ℝ := fun k => if h : k < N then dY ⟨k, h⟩ p₀ * v.2 ⟨k, h⟩ else 0 with hTY
  have hindX : ∀ m : ℕ, m ≤ N →
      |F (mixPt pv.1 p₀.1 m, p₀.2) - F p₀ - (∑ k ∈ Finset.range m, TX k)| ≤ (m : ℝ) * ε' * ‖v‖ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [mixPt_zero]
    | succ m ih =>
      intro hmN
      have hm : m < N := by omega
      have ih' := ih (by omega)
      set i : Fin N := ⟨m, hm⟩ with hi
      set q0 : (Fin N → ℝ) × (Fin N → ℝ) := (mixPt pv.1 p₀.1 m, p₀.2) with hq0
      set φ : ℝ → ℝ := fun s => F (q0.1 + Pi.single i s, q0.2) with hφ
      have hφderiv : ∀ s, s ∈ Set.uIcc 0 (v.1 i) → HasDerivAt φ (dX i (q0.1 + Pi.single i s, q0.2)) s := by
        intro s hs
        have hmem : (q0.1 + Pi.single i s, q0.2) ∈ Metric.ball p₀ δ := hsegX m hm s hs
        have hUmem : (q0.1 + Pi.single i s, q0.2) ∈ U := (hδball hmem).1
        have h1 := hderivX (q0.1 + Pi.single i s, q0.2) hUmem i
        have heq : φ = (fun h => F ((q0.1 + Pi.single i s) + Pi.single i h, q0.2)) ∘ (fun t => t - s) := by
          funext t
          simp only [Function.comp_apply, hφ]
          congr 2
          have hsingle : (Pi.single (i : Fin N) s : Fin N → ℝ) + Pi.single (i : Fin N) (t - s)
              = Pi.single (i : Fin N) t := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [Pi.single_apply, Pi.add_apply]
            · simp [Pi.single_apply, Pi.add_apply, hj]
          have hpt : q0.1 + Pi.single (i : Fin N) s + Pi.single (i : Fin N) (t - s)
              = q0.1 + Pi.single (i : Fin N) t := by rw [← hsingle]; abel
          rw [hpt]
        rw [heq]
        have h2 : HasDerivAt (fun t : ℝ => t - s) 1 s := by
          simpa using (hasDerivAt_id s).sub_const s
        have hcomp := HasDerivAt.comp_of_eq s h1 h2 (by simp)
        simpa [Function.comp_def] using hcomp
      have hstep : |φ (v.1 i) - φ 0 - dX i p₀ * v.1 i| ≤ ε' * |v.1 i| := by
        apply line_bound (dφ := fun s => dX i (q0.1 + Pi.single i s, q0.2)) (c := dX i p₀)
        · intro t ht
          exact hφderiv t ht
        · intro t ht
          have hmem : (q0.1 + Pi.single i t, q0.2) ∈ Metric.ball p₀ δ := hsegX m hm t ht
          have hclose := (hδball hmem).2.1 i
          exact hclose
      have hφvi : φ (v.1 i) = F (mixPt pv.1 p₀.1 (m + 1), p₀.2) := by
        have e1 : q0.1 + Pi.single i (v.1 i) = mixPt pv.1 p₀.1 (m + 1) := by
          rw [mixPt_succ hm pv.1 p₀.1]
          funext j
          by_cases hj : j = i
          · subst hj
            have h1 : mixPt pv.1 p₀.1 m i = p₀.1 i := by
              simp only [mixPt]; rw [if_neg (by simp [hi] : ¬ i.val < m)]
            have hy0i : q0.1 i = p₀.1 i := h1
            have hxvj : pv.1 i = p₀.1 i + v.1 i := by simp [hpv1, Pi.add_apply]
            simp only [Pi.add_apply, Pi.single_apply, if_pos rfl]
            rw [hy0i, hxvj]
            simp only [hi, ↓reduceIte]
            rw [h1]
            ring
          · have hmix2 : mixPt pv.1 p₀.1 m j = q0.1 j := rfl
            simp only [Pi.add_apply, Pi.single_apply, if_neg hj, add_zero]
            have hj2 : j ≠ ⟨m, hm⟩ := by rwa [hi] at hj
            simp [hj2, hmix2]
        show F (q0.1 + Pi.single i (v.1 i), q0.2) = F (mixPt pv.1 p₀.1 (m + 1), p₀.2)
        rw [e1]
      have hφ0 : φ 0 = F q0 := by simp [hφ]
      rw [hφvi, hφ0] at hstep
      have hTm : TX m = dX i p₀ * v.1 i := by simp [hTX, hm, hi]
      have hsum : (∑ k ∈ Finset.range (m + 1), TX k) = (∑ k ∈ Finset.range m, TX k) + TX m :=
        Finset.sum_range_succ _ _
      have hvi : |v.1 i| ≤ ‖v‖ := by
        have h1 : |v.1 i| ≤ ‖v.1‖ := by
          have := norm_le_pi_norm v.1 i
          rwa [Real.norm_eq_abs] at this
        exact le_trans h1 hv1
      have e2 : F (mixPt pv.1 p₀.1 (m + 1), p₀.2) - F p₀ - (∑ k ∈ Finset.range (m + 1), TX k)
          = (F (mixPt pv.1 p₀.1 (m + 1), p₀.2) - F q0 - dX i p₀ * v.1 i)
            + (F q0 - F p₀ - (∑ k ∈ Finset.range m, TX k)) := by
        rw [hsum, hTm]; ring
      rw [e2]
      calc |_ + _| ≤ |F (mixPt pv.1 p₀.1 (m + 1), p₀.2) - F q0 - dX i p₀ * v.1 i|
              + |F q0 - F p₀ - (∑ k ∈ Finset.range m, TX k)| := abs_add_le _ _
        _ ≤ ε' * |v.1 i| + (m : ℝ) * ε' * ‖v‖ := add_le_add hstep ih'
        _ ≤ ε' * ‖v‖ + (m : ℝ) * ε' * ‖v‖ := by
            have := mul_le_mul_of_nonneg_left hvi hε'nn
            linarith [this]
        _ = ((m + 1 : ℕ) : ℝ) * ε' * ‖v‖ := by push_cast; ring
  -- Block Y induction at frozen X = pv.1
  have hindY : ∀ n : ℕ, n ≤ N →
      |F (pv.1, mixPt pv.2 p₀.2 n) - F (pv.1, p₀.2) - (∑ k ∈ Finset.range n, TY k)|
        ≤ (n : ℝ) * ε' * ‖v‖ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [mixPt_zero]
    | succ n ih =>
      intro hnN
      have hn : n < N := by omega
      have ih' := ih (by omega)
      set i : Fin N := ⟨n, hn⟩ with hi
      set q0 : (Fin N → ℝ) × (Fin N → ℝ) := (pv.1, mixPt pv.2 p₀.2 n) with hq0
      set φ : ℝ → ℝ := fun s => F (q0.1, q0.2 + Pi.single i s) with hφ
      have hφderiv : ∀ s, s ∈ Set.uIcc 0 (v.2 i) → HasDerivAt φ (dY i (q0.1, q0.2 + Pi.single i s)) s := by
        intro s hs
        have hmem : (pv.1, q0.2 + Pi.single i s) ∈ Metric.ball p₀ δ := hsegY n hn s hs
        have hUmem : (pv.1, q0.2 + Pi.single i s) ∈ U := (hδball hmem).1
        have h1 := hderivY (pv.1, q0.2 + Pi.single i s) hUmem i
        have heq : φ = (fun h => F (pv.1, (q0.2 + Pi.single i s) + Pi.single i h)) ∘ (fun t => t - s) := by
          funext t
          simp only [Function.comp_apply, hφ]
          congr 2
          have hsingle : (Pi.single (i : Fin N) s : Fin N → ℝ) + Pi.single (i : Fin N) (t - s)
              = Pi.single (i : Fin N) t := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [Pi.single_apply, Pi.add_apply]
            · simp [Pi.single_apply, Pi.add_apply, hj]
          have hpt : q0.2 + Pi.single (i : Fin N) s + Pi.single (i : Fin N) (t - s)
              = q0.2 + Pi.single (i : Fin N) t := by rw [← hsingle]; abel
          rw [hpt]
        rw [heq]
        have h2 : HasDerivAt (fun t : ℝ => t - s) 1 s := by
          simpa using (hasDerivAt_id s).sub_const s
        have hcomp := HasDerivAt.comp_of_eq s h1 h2 (by simp)
        simpa [Function.comp_def] using hcomp
      have hstep : |φ (v.2 i) - φ 0 - dY i p₀ * v.2 i| ≤ ε' * |v.2 i| := by
        apply line_bound (dφ := fun s => dY i (pv.1, q0.2 + Pi.single i s)) (c := dY i p₀)
        · intro t ht
          exact hφderiv t ht
        · intro t ht
          have hmem : (pv.1, q0.2 + Pi.single i t) ∈ Metric.ball p₀ δ := hsegY n hn t ht
          have hclose := (hδball hmem).2.2 i
          exact hclose
      have hφvi : φ (v.2 i) = F (pv.1, mixPt pv.2 p₀.2 (n + 1)) := by
        have e1 : q0.2 + Pi.single i (v.2 i) = mixPt pv.2 p₀.2 (n + 1) := by
          rw [mixPt_succ hn pv.2 p₀.2]
          funext j
          by_cases hj : j = i
          · subst hj
            have h1 : mixPt pv.2 p₀.2 n i = p₀.2 i := by
              simp only [mixPt]; rw [if_neg (by simp [hi] : ¬ i.val < n)]
            have hy0i : q0.2 i = p₀.2 i := h1
            have hxvj : pv.2 i = p₀.2 i + v.2 i := by simp [hpv2, Pi.add_apply]
            simp only [Pi.add_apply, Pi.single_apply, if_pos rfl]
            rw [hy0i, hxvj]
            simp only [hi, ↓reduceIte]
            rw [h1]
            ring
          · have hmix2 : mixPt pv.2 p₀.2 n j = q0.2 j := rfl
            simp only [Pi.add_apply, Pi.single_apply, if_neg hj, add_zero]
            have hj2 : j ≠ ⟨n, hn⟩ := by rwa [hi] at hj
            simp [hj2, hmix2]
        show F (q0.1, q0.2 + Pi.single i (v.2 i)) = F (pv.1, mixPt pv.2 p₀.2 (n + 1))
        rw [e1]
      have hφ0 : φ 0 = F q0 := by simp [hφ]
      rw [hφvi, hφ0] at hstep
      have hTm : TY n = dY i p₀ * v.2 i := by simp [hTY, hn, hi]
      have hsum : (∑ k ∈ Finset.range (n + 1), TY k) = (∑ k ∈ Finset.range n, TY k) + TY n :=
        Finset.sum_range_succ _ _
      have hvi : |v.2 i| ≤ ‖v‖ := by
        have h1 : |v.2 i| ≤ ‖v.2‖ := by
          have := norm_le_pi_norm v.2 i
          rwa [Real.norm_eq_abs] at this
        exact le_trans h1 hv2
      have e2 : F (pv.1, mixPt pv.2 p₀.2 (n + 1)) - F (pv.1, p₀.2)
            - (∑ k ∈ Finset.range (n + 1), TY k)
          = (F (pv.1, mixPt pv.2 p₀.2 (n + 1)) - F q0 - dY i p₀ * v.2 i)
            + (F q0 - F (pv.1, p₀.2) - (∑ k ∈ Finset.range n, TY k)) := by
        rw [hsum, hTm]; ring
      rw [e2]
      calc |_ + _| ≤ |F (pv.1, mixPt pv.2 p₀.2 (n + 1)) - F q0 - dY i p₀ * v.2 i|
              + |F q0 - F (pv.1, p₀.2) - (∑ k ∈ Finset.range n, TY k)| := abs_add_le _ _
        _ ≤ ε' * |v.2 i| + (n : ℝ) * ε' * ‖v‖ := add_le_add hstep ih'
        _ ≤ ε' * ‖v‖ + (n : ℝ) * ε' * ‖v‖ := by
            have := mul_le_mul_of_nonneg_left hvi hε'nn
            linarith [this]
        _ = ((n + 1 : ℕ) : ℝ) * ε' * ‖v‖ := by push_cast; ring
  -- Combine
  have hXN := hindX N le_rfl
  rw [mixPt_N] at hXN
  have hYN := hindY N le_rfl
  rw [mixPt_N] at hYN
  -- hXN : |F (pv.1, p₀.2) - F p₀ - ∑ TX| ≤ N ε' ‖v‖ ; hYN : |F pv - F (pv.1,p₀.2) - ∑ TY| ≤ N ε' ‖v‖
  have hsumX : (∑ k ∈ Finset.range N, TX k) = ∑ i, dX i p₀ * v.1 i := by
    have h1 : ∀ i : Fin N, dX i p₀ * v.1 i = TX i.val := by
      intro i; rw [show TX i.val = dX i p₀ * v.1 i from by simp [hTX, i.isLt]]
    have h2 : (∑ i : Fin N, TX i.val) = ∑ k ∈ Finset.range N, TX k := Fin.sum_univ_eq_sum_range TX N
    rw [← h2]
    exact Finset.sum_congr rfl (fun i _ => (h1 i).symm)
  have hsumY : (∑ k ∈ Finset.range N, TY k) = ∑ i, dY i p₀ * v.2 i := by
    have h1 : ∀ i : Fin N, dY i p₀ * v.2 i = TY i.val := by
      intro i; rw [show TY i.val = dY i p₀ * v.2 i from by simp [hTY, i.isLt]]
    have h2 : (∑ i : Fin N, TY i.val) = ∑ k ∈ Finset.range N, TY k := Fin.sum_univ_eq_sum_range TY N
    rw [← h2]
    exact Finset.sum_congr rfl (fun i _ => (h1 i).symm)
  rw [hsumX] at hXN
  rw [hsumY] at hYN
  -- goal: ‖F (p₀+v) - F p₀ - candPair .. v‖ ≤ ε ‖v‖
  have hcand : candPair dX dY p₀ v = (∑ i, dX i p₀ * v.1 i) + ∑ i, dY i p₀ * v.2 i :=
    candPair_apply dX dY p₀ v
  rw [hcand, Real.norm_eq_abs]
  have hsplit : F pv - F p₀ - ((∑ i, dX i p₀ * v.1 i) + ∑ i, dY i p₀ * v.2 i)
      = (F pv - F (pv.1, p₀.2) - ∑ i, dY i p₀ * v.2 i)
        + (F (pv.1, p₀.2) - F p₀ - ∑ i, dX i p₀ * v.1 i) := by ring
  rw [hsplit]
  calc |_ + _| ≤ |F pv - F (pv.1, p₀.2) - ∑ i, dY i p₀ * v.2 i|
          + |F (pv.1, p₀.2) - F p₀ - ∑ i, dX i p₀ * v.1 i| := abs_add_le _ _
    _ ≤ (N : ℝ) * ε' * ‖v‖ + (N : ℝ) * ε' * ‖v‖ := add_le_add hYN hXN
    _ ≤ ε * ‖v‖ := by
        have h1 : 2 * ((N : ℝ) * ε') ≤ ε := by
          have hpos : (0:ℝ) < 4 * ((N : ℝ) + 1) := by positivity
          have h2 : (N : ℝ) * ε' = (N : ℝ) * (ε / (4 * ((N : ℝ) + 1))) := by rw [hε'def]
          have h3 : (N : ℝ) / (2 * ((N : ℝ) + 1)) ≤ 1 := by
            rw [div_le_one (by positivity : (0:ℝ) < 2 * ((N : ℝ) + 1))]
            have : (0:ℝ) ≤ (N : ℝ) := by positivity
            linarith
          have h4 : 2 * ((N : ℝ) * (ε / (4 * ((N : ℝ) + 1)))) = ε * ((N : ℝ) / (2 * ((N : ℝ) + 1))) := by
            have hpos2 : ((N : ℝ) + 1) ≠ 0 := by positivity
            field_simp
            ring
          rw [h2, h4]
          calc ε * ((N : ℝ) / (2 * ((N : ℝ) + 1))) ≤ ε * 1 :=
                mul_le_mul_of_nonneg_left h3 hε.le
            _ = ε := mul_one ε
        have h5 : (N : ℝ) * ε' * ‖v‖ + (N : ℝ) * ε' * ‖v‖ = (2 * ((N : ℝ) * ε')) * ‖v‖ := by ring
        rw [h5]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Derivative of a coordinate line through `Z` in direction `p`. -/
private lemma hasDerivAt_add_single (Z : Fin N → ℝ) (p : Fin N) :
    HasDerivAt (fun h : ℝ => Z + Pi.single p h) (Pi.single p (1 : ℝ) : Fin N → ℝ) 0 := by
  have h2 : HasDerivAt (fun h : ℝ => Pi.single p h)
      (Pi.single p (1 : ℝ) : Fin N → ℝ) 0 := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = p
    · subst hi
      simpa only [Pi.single_apply, ↓reduceIte] using (hasDerivAt_id' (𝕜 := ℝ) (x := (0 : ℝ)))
    · simp only [Pi.single_apply, if_neg hi]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h3 := h2.const_add Z
  simpa using h3

/-- **Diagonal chain rule for the pair function.**
If `F` has Fréchet derivative `L` at `(X, Y)`, the derivative of
`h ↦ F (X + Pi.single k h, Y + Pi.single k h)` at `0` is
`L (Pi.single k 1, 0) + L (0, Pi.single k 1)`. -/
private lemma pair_diag_hasDerivAt {F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ}
    {dX dY : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ} {X Y : Fin N → ℝ}
    (hF : HasFDerivAt F (candPair dX dY (X, Y)) (X, Y)) (k : Fin N) :
    HasDerivAt (fun h : ℝ => F (X + Pi.single k h, Y + Pi.single k h))
      (dX k (X, Y) + dY k (X, Y)) 0 := by
  have hline : HasDerivAt (fun h : ℝ => ((X + Pi.single k h, Y + Pi.single k h) :
        (Fin N → ℝ) × (Fin N → ℝ)))
      ((Pi.single k (1 : ℝ) : Fin N → ℝ), (Pi.single k (1 : ℝ) : Fin N → ℝ)) 0 :=
    (hasDerivAt_add_single X k).prodMk (hasDerivAt_add_single Y k)
  have hcomp := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hval : candPair dX dY (X, Y)
        ((Pi.single k (1 : ℝ) : Fin N → ℝ), (Pi.single k (1 : ℝ) : Fin N → ℝ))
      = dX k (X, Y) + dY k (X, Y) := by
    rw [candPair_apply]
    simp [Pi.single_apply]
  rw [Function.comp_def] at hcomp
  rw [hval] at hcomp
  exact hcomp

/-- Mixed symmetry identity, correct form: differentiating
`partialY_j a (X + s_k h) Y = -partialY_j a (X+s_k h) ((X+s_k h)-Y)` at `h=0`
(the right-hand side is `-partialY_j a` composed with the diagonal path
`h ↦ (X + s_k h, (X + s_k h) - Y)`, whose second component moves in the
*negative* `Y`-direction as `X` increases, so the diagonal derivative splits
as `-(dX - dY)`; hence the `+ dY` after the overall negation). -/
private lemma symm_mixed {a : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    {O : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hopen : IsOpen O)
    (hsym : ∀ p ∈ O, a p.1 p.2 = a p.1 (p.1 - p.2))
    (hderivY : ∀ p ∈ O, ∀ i, HasDerivAt (fun h : ℝ => a p.1 (p.2 + Pi.single i h))
      (partialY a i p.1 p.2) 0)
    (hderivXY : ∀ p ∈ O, ∀ i j,
      HasDerivAt (fun h : ℝ => partialY a i (p.1 + Pi.single j h) p.2)
        (partialX (partialY a i) j p.1 p.2) 0)
    (hderivYY : ∀ p ∈ O, ∀ i j,
      HasDerivAt (fun h : ℝ => partialY a j p.1 (p.2 + Pi.single i h))
        (partialY (partialY a j) i p.1 p.2) 0)
    (hcontXY : ∀ i j, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialX (partialY a i) j p.1 p.2) O)
    (hcontYY : ∀ i j, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialY (partialY a j) i p.1 p.2) O)
    {X Y : Fin N → ℝ} (hp : (X, Y) ∈ O) (hp' : (X, X - Y) ∈ O) (j k : Fin N) :
    partialX (partialY a j) k X Y
      = - (partialX (partialY a j) k X (X - Y)
          + partialY (partialY a j) k X (X - Y)) := by
  -- Step 1: eventual identity (no extra constant).
  have hmem1 : ∀ᶠ h in 𝓝 (0 : ℝ), ((X + Pi.single k h, Y) : (Fin N → ℝ) × (Fin N → ℝ)) ∈ O := by
    have hcont : Continuous (fun h : ℝ => ((X + Pi.single k h, Y) : (Fin N → ℝ) × (Fin N → ℝ))) :=
      (continuous_const.add (cont_single k)).prodMk continuous_const
    have hAt := hcont.continuousAt (x := (0 : ℝ))
    have hmem : ∀ᶠ p in 𝓝 ((fun h : ℝ => ((X + Pi.single k h, Y) : (Fin N → ℝ) × (Fin N → ℝ))) 0),
        p ∈ O := by
      have h0 : (fun h : ℝ => ((X + Pi.single k h, Y) : (Fin N → ℝ) × (Fin N → ℝ))) 0 = (X, Y) := by
        simp
      rw [h0]; exact hopen.mem_nhds hp
    exact hAt.eventually hmem
  have hmem2 : ∀ᶠ h in 𝓝 (0 : ℝ),
      ((X + Pi.single k h, (X + Pi.single k h) - Y) : (Fin N → ℝ) × (Fin N → ℝ)) ∈ O := by
    have hcont : Continuous (fun h : ℝ =>
        ((X + Pi.single k h, (X + Pi.single k h) - Y) : (Fin N → ℝ) × (Fin N → ℝ))) :=
      (continuous_const.add (cont_single k)).prodMk
        ((continuous_const.add (cont_single k)).sub continuous_const)
    have hAt := hcont.continuousAt (x := (0 : ℝ))
    have hmem : ∀ᶠ p in 𝓝 ((fun h : ℝ =>
        ((X + Pi.single k h, (X + Pi.single k h) - Y) : (Fin N → ℝ) × (Fin N → ℝ))) 0),
        p ∈ O := by
      have h0 : (fun h : ℝ =>
          ((X + Pi.single k h, (X + Pi.single k h) - Y) : (Fin N → ℝ) × (Fin N → ℝ))) 0
          = (X, X - Y) := by simp
      rw [h0]; exact hopen.mem_nhds hp'
    exact hAt.eventually hmem
  have hev : (fun h : ℝ => partialY a j (X + Pi.single k h) Y)
      =ᶠ[𝓝 0] (fun h : ℝ => - partialY a j (X + Pi.single k h) ((X + Pi.single k h) - Y)) := by
    filter_upwards [hmem1, hmem2] with h hh1 hh2
    exact symm_partialY hopen hsym hderivY hh1 hh2 j
  -- LHS derivative (by hypothesis, at the point `(X, Y)`).
  have hLHS : HasDerivAt (fun h : ℝ => partialY a j (X + Pi.single k h) Y)
      (partialX (partialY a j) k X Y) 0 := hderivXY (X, Y) hp j k
  -- RHS derivative: pair-Fréchet derivative of `partialY a j` at `(X, X-Y)`
  -- composed with the diagonal path `h ↦ (X + s_k h, (X + s_k h) - Y)`.
  -- The second component is `(X - Y) + s_k h`, so the diagonal derivative is
  -- `dX + dY`; negating gives `-(dX + dY) = -dX - dY`.
  -- Pair function and its coordinate partials:
  --   F := fun p => partialY a j p.1 p.2
  --   dX i := fun p => partialX (partialY a j) i p.1 p.2
  --   dY i := fun p => partialY (partialY a j) i p.1 p.2
  set F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p => partialY a j p.1 p.2 with hFdef
  set dXF : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun i p => partialX (partialY a j) i p.1 p.2 with hdXF
  set dYF : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun i p => partialY (partialY a j) i p.1 p.2 with hdYF
  have hderivXF : ∀ p ∈ O, ∀ i,
      HasDerivAt (fun h : ℝ => F (p.1 + Pi.single i h, p.2)) (dXF i p) 0 := by
    intro p hpO i
    have h := hderivXY p hpO j i
    simpa [hFdef, hdXF] using h
  have hderivYF : ∀ p ∈ O, ∀ i,
      HasDerivAt (fun h : ℝ => F (p.1, p.2 + Pi.single i h)) (dYF i p) 0 := by
    intro p hpO i
    have h := hderivYY p hpO i j
    simpa [hFdef, hdYF] using h
  have hFderiv : HasFDerivAt F (candPair dXF dYF (X, X - Y)) (X, X - Y) :=
    hasFDerivAt_pair hopen hderivXF hderivYF (fun i => hcontXY j i) (fun i => hcontYY i j) hp'
  -- Diagonal derivative at `(X, X - Y)` along `h ↦ (X + s_k h, (X - Y) + s_k h)`.
  have hdiag : HasDerivAt (fun h : ℝ => F (X + Pi.single k h, (X - Y) + Pi.single k h))
      (dXF k (X, X - Y) + dYF k (X, X - Y)) 0 :=
    pair_diag_hasDerivAt hFderiv k
  -- Rewrite the diagonal path in the form occurring in `hev`:
  -- `(X + s_k h) - Y = (X - Y) + s_k h`.
  have hpath : (fun h : ℝ => ((X + Pi.single k h, (X + Pi.single k h) - Y) :
        (Fin N → ℝ) × (Fin N → ℝ)))
      = (fun h : ℝ => ((X + Pi.single k h, (X - Y) + Pi.single k h) :
        (Fin N → ℝ) × (Fin N → ℝ))) := by
    funext h
    congr 1
    funext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    by_cases hi : i = k <;> simp [hi] <;> ring
  have hRHS : HasDerivAt (fun h : ℝ => - partialY a j (X + Pi.single k h) ((X + Pi.single k h) - Y))
      (-(partialX (partialY a j) k X (X - Y) + partialY (partialY a j) k X (X - Y))) 0 := by
    have hneg := hdiag.neg
    have hfun : (fun h : ℝ => - partialY a j (X + Pi.single k h) ((X + Pi.single k h) - Y))
        = (fun h : ℝ => - F (X + Pi.single k h, (X - Y) + Pi.single k h)) := by
      funext h
      have e : (X + Pi.single k h) - Y = (X - Y) + Pi.single k h := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        by_cases hi : i = k <;> simp [hi] <;> ring
      simp [hFdef, e]
    rw [hfun]
    have hneg2 : HasDerivAt (fun h : ℝ => - F (X + Pi.single k h, (X - Y) + Pi.single k h))
        (-(dXF k (X, X - Y) + dYF k (X, X - Y))) 0 := by
      have htmp := hdiag.neg
      have hfun2 : (fun h : ℝ => - F (X + Pi.single k h, (X - Y) + Pi.single k h))
          = -(fun h : ℝ => F (X + Pi.single k h, (X - Y) + Pi.single k h)) := by
        funext t; simp
      rw [hfun2]; exact htmp
    simpa [hdXF, hdYF] using hneg2
  -- Uniqueness of the derivative along the eventual identity.
  have hRHS' := hRHS.congr_of_eventuallyEq hev
  exact hLHS.unique hRHS'

/-- **Symmetry of the second `Y`-partials (Clairaut in the `Y` variable).**
For fixed `X`, the slice `Y ↦ a X Y` is `C²` on the open set
`{Y | (X, Y) ∈ O}`: its coordinate `Y`-partials have continuous `Y`-partials,
so by `hasFDerivAt_of_coord` the slice is differentiable with continuous
derivative, i.e. `ContDiffOn ℝ 2` on that open set near `Y`.  Mathlib's
`ContDiffAt.isSymmSndFDerivAt` then gives symmetry of the second derivative,
which evaluated on `Pi.single i 1` and `Pi.single j 1` yields the claim
(the off-diagonal terms vanish because the derivative action factors through
the coordinate projections). -/
private lemma symm_YY {a : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    {O : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hopen : IsOpen O)
    (hderivY : ∀ p ∈ O, ∀ i, HasDerivAt (fun h : ℝ => a p.1 (p.2 + Pi.single i h))
      (partialY a i p.1 p.2) 0)
    (hcontY : ∀ i, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialY a i p.1 p.2) O)
    (hderivYY : ∀ p ∈ O, ∀ i j,
      HasDerivAt (fun h : ℝ => partialY a j p.1 (p.2 + Pi.single i h))
        (partialY (partialY a j) i p.1 p.2) 0)
    (hcontYY : ∀ i j, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialY (partialY a j) i p.1 p.2) O)
    {X Y : Fin N → ℝ} (hp : (X, Y) ∈ O) (i j : Fin N) :
    partialY (partialY a j) i X Y = partialY (partialY a i) j X Y := by
  -- V : an open neighbourhood of Y on which the slice is C^2.
  set V : Set (Fin N → ℝ) := {Z | (X, Z) ∈ O} with hVdef
  have hVopen : IsOpen V := by
    have hcont : Continuous (fun Z : Fin N → ℝ => ((X, Z) : (Fin N → ℝ) × (Fin N → ℝ))) :=
      continuous_const.prodMk continuous_id
    exact hopen.preimage hcont
  have hYV : Y ∈ V := hp
  -- Slice functions.
  set g : (Fin N → ℝ) → ℝ := fun Z => a X Z with hgdef
  set dg : Fin N → (Fin N → ℝ) → ℝ := fun l Z => partialY a l X Z with hdgdef
  -- dg is continuous on V.
  have hdgcont : ∀ l, ContinuousOn (dg l) V := by
    intro l
    have hmap : Set.MapsTo (fun Z : Fin N → ℝ => ((X, Z) : (Fin N → ℝ) × (Fin N → ℝ))) V O := by
      intro Z hZ
      exact hZ
    have hcont := (hcontY l).comp (continuousOn_const.prodMk continuousOn_id) hmap
    simpa [hdgdef, Function.comp_def] using hcont
  -- g has coordinate derivatives dg on V.
  have hgderiv : ∀ Z ∈ V, ∀ l, HasDerivAt (fun h : ℝ => g (Z + Pi.single l h)) (dg l Z) 0 := by
    intro Z hZ l
    have h := hderivY (X, Z) hZ l
    simpa [hgdef, hdgdef] using h
  -- Hence g is differentiable on V with derivative cand dg.
  have hgF : ∀ Z ∈ V, HasFDerivAt g (cand dg Z) Z :=
    fun Z hZ => hasFDerivAt_of_coord hVopen hgderiv hdgcont hZ
  -- cand dg is C^1 on V: each coordinate action is C^1 because its
  -- coordinate partials are continuous on V.
  have hdgFderiv : ∀ l Z, Z ∈ V →
      HasFDerivAt (dg l) (cand (fun m W => partialY (partialY a l) m X W) Z) Z := by
    intro l Z hZ
    have hderiv : ∀ W ∈ V, ∀ m,
        HasDerivAt (fun h : ℝ => dg l (W + Pi.single m h))
          (partialY (partialY a l) m X W) 0 := by
      intro W hW m
      have h := hderivYY (X, W) hW m l
      simpa [hdgdef] using h
    have hcont : ∀ m, ContinuousOn (fun W => partialY (partialY a l) m X W) V := by
      intro m
      have hmap : Set.MapsTo (fun W : Fin N → ℝ => ((X, W) : (Fin N → ℝ) × (Fin N → ℝ))) V O := by
        intro W hW
        exact hW
      have hc := (hcontYY m l).comp (continuousOn_const.prodMk continuousOn_id) hmap
      simpa [Function.comp_def] using hc
    exact hasFDerivAt_of_coord hVopen hderiv hcont hZ
  -- Therefore each dg l is C^1 on V.
  have hdgC1 : ∀ l, ContDiffOn ℝ 1 (dg l) V := by
    intro l
    have h01 : ((0 : WithTop ℕ∞) + 1) = 1 := by simp
    rw [← h01, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro Z hZV
    refine ⟨V, ?_, by simp, cand (fun m W => partialY (partialY a l) m X W), ?_, ?_⟩
    · have hmem : V ∈ 𝓝[insert Z V] Z := by
        have : insert Z V = V := by
          rw [Set.insert_eq_of_mem hZV]
        rw [this]
        exact mem_nhdsWithin_of_mem_nhds (hVopen.mem_nhds hZV)
      exact hmem
    · intro W hWV
      exact (hdgFderiv l W hWV).hasFDerivWithinAt
    · rw [contDiffOn_zero]
      intro Z hZV
      -- ContinuousAt of cand via continuity of each dg-action; use the
      -- explicit formula cand dg Z v = ∑ m, (partialY (partialY a l) m X Z) * v m.
      have hcont : ∀ m, ContinuousAt (fun W => partialY (partialY a l) m X W) Z := by
        intro m
        have hmap : Set.MapsTo (fun W : Fin N → ℝ => ((X, W) : (Fin N → ℝ) × (Fin N → ℝ))) V O := by
          intro W hW; exact hW
        have hc := (hcontYY m l).comp (continuousOn_const.prodMk continuousOn_id) hmap
        have hcAt := hc.continuousAt (hVopen.mem_nhds hZV)
        simpa [Function.comp_def] using hcAt
      -- cand as a function of W: W ↦ ∑ m, (c m W) • proj m, continuous at Z
      -- because each term is continuous.  Prove via `ContinuousAt` of the sum
      -- through the explicit action formula and continuity of smul.
      have hcont_cand : ContinuousAt (fun W => cand (fun m U => partialY (partialY a l) m X U) W) Z := by
        have heq : (fun W => cand (fun m U => partialY (partialY a l) m X U) W)
            = (fun W => ∑ m, (partialY (partialY a l) m X W) •
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) m)) := by
          funext W
          simp [cand]
        rw [heq]
        apply tendsto_finsetSum
        intro m _
        exact ((hcont m).smul continuousAt_const).tendsto
      exact hcont_cand.continuousWithinAt
  -- Hence cand dg is C^1 on V (sum of C^1 smul terms), and g is C^2 on V.
  have hcandC1 : ContDiffOn ℝ 1 (fun Z => cand dg Z) V := by
    have heq : (fun Z => cand dg Z)
        = (fun Z => ∑ l, (dg l Z) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)) := by
      funext Z
      simp [cand, hdgdef]
    rw [heq]
    apply ContDiffOn.sum
    intro l _
    exact (hdgC1 l).smul contDiffOn_const
  have hgC2 : ContDiffOn ℝ 2 g V := by
    have h12 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [← h12, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro Z hZV
    refine ⟨V, ?_, (by intro htop; simp at htop), cand dg, ?_, ?_⟩
    · have : insert Z V = V := Set.insert_eq_of_mem hZV
      rw [this]
      exact mem_nhdsWithin_of_mem_nhds (hVopen.mem_nhds hZV)
    · intro W hWV
      exact (hgF W hWV).hasFDerivWithinAt
    · exact hcandC1
  -- g is C^2 at Y.
  have hgAt : ContDiffAt ℝ 2 g Y := hgC2.contDiffAt (hVopen.mem_nhds hYV)
  -- Symmetry of the second derivative at Y.
  have hsymm : IsSymmSndFDerivAt ℝ g Y :=
    hgAt.isSymmSndFDerivAt (by simp)
  -- Evaluate on e_i, e_j.
  have hsym_apply := hsymm.eq (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  -- Identify the second derivative entry with the coordinate partial.
  -- Let Φ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℝ) be Φ Z := cand dg Z, and
  -- Φ' : that space →L[ℝ] ((Fin N → ℝ) →L[ℝ] ((Fin N → ℝ) →L[ℝ] ℝ)) be its
  -- derivative candidate along e_i.  Along the line Z = Y + s • e_i (smul by
  -- a scalar s), Φ Z = ∑ l, (dg l Z) • proj l with
  -- dg l (Y + Pi.single i s) having derivative partialY (partialY a l) i X Y
  -- at s = 0.  Hence the directional derivative of Φ in direction e_i, applied
  -- to e_j, equals ∑ l, (partialY (partialY a l) i X Y) * (proj l) (e_j)
  -- = partialY (partialY a j) i X Y.
  -- This is formalized by: fderiv ℝ (fderiv ℝ g) Y = fderiv ℝ Φ Y
  -- (as Φ =ᶠ[𝓝 Y] fderiv ℝ g), and the HasFDerivAt of Φ at Y computed as a sum.
  have hPhi : ∀ᶠ Z in 𝓝 Y, fderiv ℝ g Z = cand dg Z := by
    filter_upwards [hVopen.mem_nhds hYV] with Z hZ
    exact (hgF Z hZ).fderiv
  -- HasFDerivAt of Φ at Y, with derivative
  --   Ψ := ∑ l, (cand (fun m W => partialY (partialY a l) m X W) Y).smulRight (proj l)
  -- (the correct Fréchet derivative: Φ Z = ∑ l, (dg l Z) • proj l, and
  -- DΦ_Y v = ∑ l, (D(dg l)_Y v) • proj l).  Evaluating Ψ e_i e_j picks out
  -- the l = j term and the m-component i of D(dg j)_Y e_i, i.e.
  -- partialY (partialY a j) i X Y.
  set Ψ : (Fin N → ℝ) →L[ℝ] ((Fin N → ℝ) →L[ℝ] ℝ) :=
    ∑ l, (cand (fun m W => partialY (partialY a l) m X W) Y).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l) with hΨdef
  have hPhiF : HasFDerivAt (fun Z => cand dg Z) Ψ Y := by
    have heq : (fun Z => cand dg Z)
        = (fun Z : Fin N → ℝ => ∑ l, (dg l Z) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)) := by
      funext Z
      simp [cand]
    rw [heq, hΨdef]
    have hfun : (fun Z : Fin N → ℝ => ∑ l, (dg l Z) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l))
        = ∑ l, (fun Z : Fin N → ℝ => (dg l Z) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)) := by
      funext Z
      simp [Finset.sum_apply]
    rw [hfun]
    apply HasFDerivAt.sum
    intro l _
    have h := hdgFderiv l Y hYV
    have hsmul := h.smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)
    exact hsmul
  -- fderiv ℝ (fderiv ℝ g) Y = Ψ.
  have hfderiv2 : fderiv ℝ (fderiv ℝ g) Y = Ψ := by
    have h1 : fderiv ℝ (fderiv ℝ g) Y = fderiv ℝ (fun Z => cand dg Z) Y := by
      have hevEq : (fderiv ℝ g) =ᶠ[𝓝 Y] (fun Z => cand dg Z) := hPhi
      exact hevEq.fderiv_eq
    rw [h1]
    exact hPhiF.fderiv
  -- Evaluate Ψ on e_i then e_j.
  have hPsi_apply : ∀ (a1 a2 : Fin N),
      Ψ (Pi.single a1 (1 : ℝ)) (Pi.single a2 (1 : ℝ))
        = partialY (partialY a a2) a1 X Y := by
    intro a1 a2
    rw [hΨdef]
    simp only [ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_single a2]
    · simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one]
      rw [cand_apply, Finset.sum_eq_single a1]
      · simp [Pi.single_apply]
      · intro m _ hm
        simp [Pi.single_apply, Ne.symm hm]
      · intro hcon
        exact absurd (Finset.mem_univ a1) hcon
    · intro l _ hl
      simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_apply,
        ContinuousLinearMap.proj_apply]
      rw [cand_apply, Finset.sum_eq_single_of_mem a1 (Finset.mem_univ a1)
        (fun m _ hm => by simp [Ne.symm hm])]
      simp [hl]
    · intro hcon
      exact absurd (Finset.mem_univ a2) hcon
  -- The symmetric second derivative entry equals both coordinate partials.
  have hentry1 : (fderiv ℝ (fderiv ℝ g) Y) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
      = partialY (partialY a j) i X Y := by
    rw [hfderiv2]
    exact hPsi_apply i j
  have hentry2 : (fderiv ℝ (fderiv ℝ g) Y) (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
      = partialY (partialY a i) j X Y := by
    rw [hfderiv2]
    exact hPsi_apply j i
  rw [hentry1, hentry2] at hsym_apply
  exact hsym_apply

/-- Lemma 4.4, p. 19, for exactly C¹,² partial regularity. -/
theorem lemma_4_4 {N : ℕ}
    (a : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (O : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (hopen : IsOpen O) (hzero : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) ∈ O)
    (hreg : IsC12On a O)
    (hsym : ∀ p ∈ O, a p.1 p.2 = a p.1 (p.1 - p.2)) :
    ∀ j k : Fin N,
      partialX (partialY a j) k 0 0 =
        -(1 / 2 : ℝ) * partialY (partialY a k) j 0 0 := by
  -- Unpack the C¹,² regularity package.
  obtain ⟨hderiv, hcont, hderiv2, hcont2⟩ := hreg
  -- Component projections.
  have hderivX : ∀ p ∈ O, ∀ i,
      HasDerivAt (fun h : ℝ => a (p.1 + Pi.single i h) p.2) (partialX a i p.1 p.2) 0 :=
    fun p hp i => (hderiv p hp i).1
  have hderivY : ∀ p ∈ O, ∀ i,
      HasDerivAt (fun h : ℝ => a p.1 (p.2 + Pi.single i h)) (partialY a i p.1 p.2) 0 :=
    fun p hp i => (hderiv p hp i).2
  have hcontX : ∀ i, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialX a i p.1 p.2) O := fun i => (hcont i).1
  have hcontY : ∀ i, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialY a i p.1 p.2) O := fun i => (hcont i).2
  have hderivYY : ∀ p ∈ O, ∀ i j,
      HasDerivAt (fun h : ℝ => partialY a j p.1 (p.2 + Pi.single i h))
        (partialY (partialY a j) i p.1 p.2) 0 :=
    fun p hp i j => (hderiv2 p hp i j).1
  have hderivXY : ∀ p ∈ O, ∀ i j,
      HasDerivAt (fun h : ℝ => partialY a i (p.1 + Pi.single j h) p.2)
        (partialX (partialY a i) j p.1 p.2) 0 :=
    fun p hp i j => (hderiv2 p hp i j).2.1
  have hcontYY : ∀ i j, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialY (partialY a j) i p.1 p.2) O := fun i j => (hcont2 i j).1
  have hcontXY : ∀ i j, ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      partialX (partialY a i) j p.1 p.2) O := fun i j => (hcont2 i j).2.1
  -- Point (0,0) data.  Note (0,0) - (0,0) = (0,0).
  have h00 : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) ∈ O := hzero
  have hsub : ((0 : Fin N → ℝ) - (0 : Fin N → ℝ)) = (0 : Fin N → ℝ) := by simp
  intro j k
  -- Identity A (mixed symmetry at (0,0), with j := j, k := k):
  --   partialX (partialY a j) k 0 0
  --     = - (partialX (partialY a j) k 0 0 + partialY (partialY a j) k 0 0)
  -- since X - Y = 0 - 0 = 0.
  have hA : partialX (partialY a j) k 0 0
      = -(partialX (partialY a j) k 0 0 + partialY (partialY a j) k 0 0) := by
    have h := symm_mixed hopen hsym hderivY hderivXY hderivYY hcontXY hcontYY
      (X := (0 : Fin N → ℝ)) (Y := (0 : Fin N → ℝ)) h00 (by simpa using h00) j k
    simpa using h
  -- Identity B (YY-symmetry / Clairaut in Y at (0,0), with (i, j) := (k, j)):
  --   partialY (partialY a j) k 0 0 = partialY (partialY a k) j 0 0.
  have hB : partialY (partialY a j) k 0 0 = partialY (partialY a k) j 0 0 :=
    symm_YY hopen hderivY hcontY hderivYY hcontYY h00 k j
  -- Algebra: hA says 2 * partialX (partialY a j) k 0 0
  --               = - partialY (partialY a j) k 0 0,
  -- and hB rewrites the right-hand side.
  linarith [hA, hB]

end EntFluctCDS.GreenKubo

theorem solution {N : ℕ}
    (a : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (O : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (hopen : IsOpen O) (hzero : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) ∈ O)
    (hreg : EntFluctCDS.GreenKubo.IsC12On a O)
    (hsym : ∀ p ∈ O, a p.1 p.2 = a p.1 (p.1 - p.2)) :
    ∀ j k : Fin N,
      EntFluctCDS.GreenKubo.partialX (EntFluctCDS.GreenKubo.partialY a j) k 0 0 =
        -(1 / 2 : ℝ) * EntFluctCDS.GreenKubo.partialY (EntFluctCDS.GreenKubo.partialY a k) j 0 0 :=
  EntFluctCDS.GreenKubo.lemma_4_4 a O hopen hzero hreg hsym


