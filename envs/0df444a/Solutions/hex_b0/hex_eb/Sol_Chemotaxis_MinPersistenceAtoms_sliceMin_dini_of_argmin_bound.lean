-- Prove2me | solution 1 for Chemotaxis.MinPersistenceAtoms.sliceMin_dini_of_argmin_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:59.430297+00:00
-- url     : https://prove2.me/submissions/848b724d-f8ca-4671-954f-090f2dc5ccd7

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Cluster point of argmins is an argmin.**  With `m t := sInf (F t '' [0,1])`
continuous and `F` jointly continuous, a sequence of argmins `x_n` for times
`z_n → x` has a subsequence converging to a spatial argmin `x*` of `F x`. -/
theorem sliceMin_cluster_argmin
    {F : ℝ → ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hm_cont : ContinuousOn (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1))
      (Set.Icc a b))
    {zs : ℕ → ℝ} (hz_mem : ∀ n, zs n ∈ Set.Icc a b)
    (hz_lim : Tendsto zs atTop (nhds x))
    {xs : ℕ → ℝ} (hx_mem : ∀ n, xs n ∈ Set.Icc (0 : ℝ) 1)
    (hx_argmin : ∀ n, F (zs n) (xs n) = sInf (F (zs n) '' Set.Icc (0 : ℝ) 1)) :
    ∃ (xstar : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ xstar ∈ Set.Icc (0:ℝ) 1 ∧
      F x xstar = sInf (F x '' Set.Icc (0:ℝ) 1) ∧
      Tendsto (fun k => xs (φ k)) atTop (nhds xstar) := by
  -- Subsequence of argmins converging in `[0,1]`.
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq hx_mem
  refine ⟨xstar, φ, hφ_mono, hxstar_mem, ?_, hφ_lim⟩
  -- The paired sequence `(z_{φ k}, x_{φ k}) → (x, xstar)` in the slab.
  have hpair_lim : Tendsto (fun k => (zs (φ k), xs (φ k))) atTop
      (nhds (x, xstar)) :=
    (hz_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim
  have hpair_mem : ∀ k, (zs (φ k), xs (φ k))
      ∈ Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1 :=
    fun k => ⟨hz_mem (φ k), hx_mem (φ k)⟩
  -- `F (z_{φk}) (x_{φk}) → F x xstar`  (joint continuity).
  have hF_lim : Tendsto (fun k => F (zs (φ k)) (xs (φ k))) atTop
      (nhds (F x xstar)) := by
    have hcwa : ContinuousWithinAt (Function.uncurry F)
        (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) (x, xstar) := hF (x, xstar) ⟨hx, hxstar_mem⟩
    have := hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpair_lim, Filter.Eventually.of_forall hpair_mem⟩)
    exact this
  -- `m (z_{φk}) → m x`  (continuity of the minimum trajectory).
  have hm_lim : Tendsto (fun k => sInf (F (zs (φ k)) '' Set.Icc (0:ℝ) 1)) atTop
      (nhds (sInf (F x '' Set.Icc (0:ℝ) 1))) := by
    have hcwa : ContinuousWithinAt (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
        (Set.Icc a b) x := hm_cont x hx
    exact hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz_lim.comp hφ_mono.tendsto_atTop,
        Filter.Eventually.of_forall (fun k => hz_mem (φ k))⟩)
  -- The two limits agree termwise via the argmin identity.
  have heq : (fun k => F (zs (φ k)) (xs (φ k)))
      = fun k => sInf (F (zs (φ k)) '' Set.Icc (0:ℝ) 1) :=
    funext fun k => hx_argmin (φ k)
  rw [heq] at hF_lim
  exact tendsto_nhds_unique hF_lim hm_lim
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Slice-minimum slope step.**  With `m t := sInf (F t '' [0,1])`, the
later-argmin comparison + Lagrange MVT give `m x − m z ≤ (x − z)·∂ₛF(ξ,x_z)`
for some interior `ξ` and argmin `x_z` at `z`. -/
theorem sliceMin_diff_le_slope
    {F : ℝ → ℝ → ℝ} {a b x z : ℝ}
    (hz : z ∈ Set.Icc a b) (hxIcc : x ∈ Set.Icc a b) (hxz : x < z)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc x z))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo x z,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s) :
    ∃ ξ ∈ Set.Ioo x z, ∃ xz ∈ Set.Icc (0:ℝ) 1,
      F z xz = sInf (F z '' Set.Icc (0:ℝ) 1) ∧
      sInf (F x '' Set.Icc (0:ℝ) 1) - sInf (F z '' Set.Icc (0:ℝ) 1)
        ≤ (x - z) * deriv (fun r => F r xz) ξ := by
  -- Argmin at `z`.
  obtain ⟨xz, hxz_mem, hFz_eq⟩ := sliceMin_isMinOn hz hF
  -- MVT for the time-slice at `xz` on `[x,z]`.
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun r => F r xz) (deriv (fun r => F r xz)) hxz
    (hslice_cont xz hxz_mem) (fun s hs => hslice_diff xz hxz_mem s hs)
  refine ⟨ξ, hξ_mem, xz, hxz_mem, hFz_eq, ?_⟩
  -- `m z = F z xz`; `m x ≤ F x xz`.
  have hmz : sInf (F z '' Set.Icc (0:ℝ) 1) = F z xz := hFz_eq.symm
  -- `F x '' [0,1]` is compact ⇒ bdd below.
  have hslice_x : ContinuousOn (F x) (Set.Icc (0:ℝ) 1) := by
    intro y hy
    have := hF (x, y) ⟨hxIcc, hy⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun w hw => ⟨hxIcc, hw⟩) : ContinuousWithinAt (fun w => F x w) _ y)
  have hbdd : BddBelow (F x '' Set.Icc (0:ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hslice_x).bddBelow
  have hmx_le : sInf (F x '' Set.Icc (0:ℝ) 1) ≤ F x xz :=
    csInf_le hbdd (Set.mem_image_of_mem _ hxz_mem)
  -- Convert the slope identity.
  have hslope : deriv (fun r => F r xz) ξ = (F z xz - F x xz) / (z - x) := hξ_eq
  have hzx_pos : 0 < z - x := by linarith
  have hdiff_eq : F x xz - F z xz = (x - z) * deriv (fun r => F r xz) ξ := by
    rw [hslope]
    field_simp
    ring
  calc sInf (F x '' Set.Icc (0:ℝ) 1) - sInf (F z '' Set.Icc (0:ℝ) 1)
      ≤ F x xz - F z xz := by rw [hmz]; linarith [hmx_le]
    _ = (x - z) * deriv (fun r => F r xz) ξ := hdiff_eq
end Chemotaxis.MinPersistenceAtoms
end
end

open Set Filter Topology
open Chemotaxis
open Chemotaxis.MinPersistenceAtoms

theorem solution
    {F : ℝ → ℝ → ℝ} {a b Kp : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s)
    (hm_cont : ContinuousOn (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1))
      (Set.Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sInf (F s '' Set.Icc (0 : ℝ) 1) →
      -Kp * sInf (F s '' Set.Icc (0 : ℝ) 1) ≤ deriv (fun r => F r xs) s) :
    ∀ x ∈ Set.Ico a b, ∀ r : ℝ,
      Kp * sInf (F x '' Set.Icc (0:ℝ) 1) < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (sInf (F x '' Set.Icc (0:ℝ) 1)
          - sInf (F z '' Set.Icc (0:ℝ) 1)) < r := by
  intro x hx r hr
  set m : ℝ → ℝ := fun t => sInf (F t '' Set.Icc (0:ℝ) 1) with hm_def
  by_contra hcon
  rw [not_frequently] at hcon
  have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x), r ≤ (z - x)⁻¹ * (m x - m z) := by
    filter_upwards [hcon] with z hz using le_of_not_gt hz
  obtain ⟨c0, hc0_gt, hc0_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hxb : x < b := hx.2
  have hxa : a ≤ x := hx.1
  set c : ℝ := min c0 b with hc_def
  have hxc : x < c := lt_min hc0_gt hxb
  have hcb : c ≤ b := min_le_right c0 b
  have hcc0 : c ≤ c0 := min_le_left c0 b
  set zs : ℕ → ℝ := fun n => x + (c - x) / (n + 2) with hzs_def
  have hcx_pos : 0 < c - x := by linarith
  have hzs_gt : ∀ n, x < zs n := fun n => by
    simp only [hzs_def]; have : 0 < (c - x) / ((n:ℝ) + 2) := by positivity
    linarith
  have hzs_lt : ∀ n, zs n < c := fun n => by
    simp only [hzs_def]
    have hlt : (c - x) / ((n : ℝ) + 2) < c - x := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hcx_pos, (by positivity : (0:ℝ) ≤ (n:ℝ))]
    linarith
  have hzs_memIcc : ∀ n, zs n ∈ Set.Icc a b := fun n =>
    ⟨le_trans hxa (hzs_gt n).le, le_trans (hzs_lt n).le hcb⟩
  have hzs_memIoo : ∀ n, zs n ∈ Set.Ioo x c0 := fun n =>
    ⟨hzs_gt n, lt_of_lt_of_le (hzs_lt n) hcc0⟩
  have hzs_lim : Tendsto zs atTop (nhds x) := by
    have h0 : Tendsto (fun n : ℕ => (c - x) / ((n:ℝ) + 2)) atTop (nhds 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hzs_def] using (tendsto_const_nhds.add h0)
  have hxIcc : x ∈ Set.Icc a b := ⟨hxa, hxb.le⟩
  -- Per-step: `∃ ξ_n, xz_n` argmin with `∂ₛF(ξ_n, xz_n) ≤ −r`.
  have hstep : ∀ n, ∃ ξ xz, ξ ∈ Set.Ioo x (zs n) ∧ xz ∈ Set.Icc (0:ℝ) 1 ∧
      F (zs n) xz = m (zs n) ∧ deriv (fun w => F w xz) ξ ≤ -r := by
    intro n
    obtain ⟨ξ, hξ_mem, xz, hxz_mem, hxz_argmin, hslope⟩ := sliceMin_diff_le_slope
      (hzs_memIcc n) hxIcc (hzs_gt n) hF
      (fun y hy => (hslice_cont y hy).mono (Set.Icc_subset_Icc hxa
        (le_trans (hzs_lt n).le hcb)))
      (fun y hy s hs => hslice_diff y hy s
        ⟨lt_of_le_of_lt hxa hs.1, lt_of_lt_of_le hs.2 (le_trans (hzs_lt n).le hcb)⟩)
    rw [show sInf (F x '' Set.Icc (0:ℝ) 1) = m x from rfl,
      show sInf (F (zs n) '' Set.Icc (0:ℝ) 1) = m (zs n) from rfl] at hslope
    refine ⟨ξ, xz, hξ_mem, hxz_mem, hxz_argmin, ?_⟩
    have hzx_pos : 0 < zs n - x := by linarith [hzs_gt n]
    have hr_le : r ≤ (zs n - x)⁻¹ * (m x - m (zs n)) := hc0_sub (hzs_memIoo n)
    have h2 : r * (zs n - x) ≤ m x - m (zs n) := by
      rw [inv_mul_eq_div, le_div_iff₀ hzx_pos] at hr_le
      exact hr_le
    have h3 : r * (zs n - x) ≤ (x - zs n) * deriv (fun w => F w xz) ξ :=
      le_trans h2 hslope
    have h3' : r * (zs n - x) ≤ -((zs n - x) * deriv (fun w => F w xz) ξ) := by
      have heq : (x - zs n) * deriv (fun w => F w xz) ξ
          = -((zs n - x) * deriv (fun w => F w xz) ξ) := by ring
      rw [← heq]; exact h3
    have h4 : (zs n - x) * deriv (fun w => F w xz) ξ ≤ (zs n - x) * (-r) := by
      have heq2 : (zs n - x) * (-r) = -(r * (zs n - x)) := by ring
      rw [heq2]; linarith [h3']
    exact le_of_mul_le_mul_left h4 hzx_pos
  choose ξs xzs hξ_mem hxz_mem hxz_argmin hkey using hstep
  -- Cluster point of argmins is an argmin of `F x`.
  obtain ⟨xstar, φ, hφ_mono, hxstar_mem, hFx_eq, hxz_lim⟩ :=
    sliceMin_cluster_argmin hxIcc hF hm_cont hzs_memIcc hzs_lim hxz_mem hxz_argmin
  -- `ξ_{φk} → x` by squeezing in `(x, z_{φk})`.
  have hξ_lim : Tendsto (fun k => ξs (φ k)) atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hzs_lim.comp hφ_mono.tendsto_atTop)
      (fun k => (hξ_mem (φ k)).1.le) (fun k => (hξ_mem (φ k)).2.le)
  -- Paired sequence `(ξ_{φk}, xz_{φk}) → (x, xstar)` in the slab.
  have hpair_lim : Tendsto (fun k => (ξs (φ k), xzs (φ k))) atTop
      (nhds (x, xstar)) := hξ_lim.prodMk_nhds hxz_lim
  have hpair_mem : ∀ k, (ξs (φ k), xzs (φ k))
      ∈ Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1 := fun k =>
    ⟨⟨le_trans hxa (hξ_mem (φ k)).1.le,
        le_trans (hξ_mem (φ k)).2.le (le_trans (hzs_lt (φ k)).le hcb)⟩,
      hxz_mem (φ k)⟩
  -- `∂ₛF(ξ_{φk}, xz_{φk}) → ∂ₛF(x, xstar)` (joint continuity).
  have hdF_lim : Tendsto (fun k => deriv (fun w => F w (xzs (φ k))) (ξs (φ k)))
      atTop (nhds (deriv (fun w => F w xstar) x)) := by
    have hcwa : ContinuousWithinAt
        (Function.uncurry (fun s y => deriv (fun w => F w y) s))
        (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) (x, xstar) :=
      hdF_cont (x, xstar) ⟨hxIcc, hxstar_mem⟩
    exact hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpair_lim, Filter.Eventually.of_forall hpair_mem⟩)
  -- The limit is `≤ −r`.
  have hle : deriv (fun w => F w xstar) x ≤ -r :=
    le_of_tendsto hdF_lim (Filter.Eventually.of_forall (fun k => hkey (φ k)))
  -- But the min-point bound gives `−Kp·m x ≤ ∂ₛF(x, xstar)`.
  have hge : -Kp * m x ≤ deriv (fun w => F w xstar) x := by
    have := hbound x hxIcc xstar hxstar_mem hFx_eq
    rwa [show sInf (F x '' Set.Icc (0:ℝ) 1) = m x from rfl] at this
  -- Contradiction with `Kp·m x < r`.
  have hcontra : r ≤ Kp * m x := by nlinarith [hle, hge]
  exact absurd hr (not_lt.mpr hcontra)
