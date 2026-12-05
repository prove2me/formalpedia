-- Prove2me | solution 1 for FiniteEnergyPlane.leavesRadiate_of_eq_off_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:46:42.109547+00:00
-- url     : https://prove2.me/submissions/027a2337-3076-4877-976b-a711b698e72a

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_fb.hex_b0.Thm_FiniteEnergyPlane_lt_of_le_of_hasDerivWithinAt_pos_at_level
import Theorems.hex_fa.hex_ee.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded
import Theorems.hex_fa.hex_1e.Thm_FiniteEnergyPlane_exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem leavesRadiate_of_eq_off_sublevel_aux (X Y : ℂ → ℂ) (hY : ContDiff ℝ 1 Y) (Q : ℂ → ℝ)
    (hQ : ContDiff ℝ 1 Q) (q : ℝ) (hq : 0 < q) (z₀ : ℂ) (hN : IsCompact {z | Q z ≤ q})
    (hN1 : {z | Q z ≤ q} ⊆ ball 0 1) (hQ0 : Q z₀ = 0) (hY0 : Y z₀ = 0)
    (hpos : ∀ z, Q z ≤ q → z ≠ z₀ →
      0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧ 0 < fderiv ℝ Q z (Y z))
    (hXY : ∀ z, q ≤ Q z → X z = Y z)
    (hX : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (X (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (Y (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1 := by
  classical
  ------------------------------------------------------------------
  -- Basic facts about `Q`
  ------------------------------------------------------------------
  have hQc : Continuous Q := hQ.continuous
  have hQd : ∀ z, HasFDerivAt Q (fderiv ℝ Q z) z := fun z =>
    ((hQ.differentiable (by norm_num)) z).hasFDerivAt
  have hNcb : ∀ z, Q z ≤ q → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall (hN1 hz)
  have hQne : ∀ z, Q z = q → z ≠ z₀ := by
    intro z hz h
    rw [h, hQ0] at hz
    linarith
  set W : ℂ → ℝ := fun z => fderiv ℝ Q z (Y z) with hWdef
  have hWc : Continuous W :=
    (hQ.continuous_fderiv (by norm_num)).clm_apply hY.continuous
  ------------------------------------------------------------------
  -- A globally Lipschitz bounded modification `Ỹ` of `Y`, equal to `Y` on the closed unit disk
  ------------------------------------------------------------------
  let c : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  set Yt : ℂ → ℂ := fun z => c z • Y z with hYtdef
  have hYtC : ContDiff ℝ 1 Yt := (c.contDiff (n := 1)).smul hY
  have hYtS : HasCompactSupport Yt := c.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := hYtC.lipschitzWith_of_hasCompactSupport hYtS (by norm_num)
  obtain ⟨B, hB⟩ := hYtS.exists_bound_of_continuous hYtC.continuous
  have hYtY : ∀ z ∈ closedBall (0 : ℂ) 1, Yt z = Y z := by
    intro z hz
    have : c z = 1 := c.one_of_mem_closedBall (by
      have := mem_closedBall.mp hz
      show z ∈ closedBall (0 : ℂ) 2
      rw [mem_closedBall]; linarith)
    simp [hYtdef, this]
  have hYtz₀ : Yt z₀ = 0 := by
    rw [hYtY z₀ (hNcb z₀ (by rw [hQ0]; exact hq.le)), hY0]
  -- the flow
  have hflow := fun x : ℂ => existsUnique_integralCurve_of_lipschitzWith_of_bounded hL hB x
  choose γ hγ using fun x => (hflow x).exists
  have hγ0 : ∀ x, γ x 0 = x := fun x => (hγ x).1
  have hγd : ∀ x t, HasDerivAt (γ x) (Yt (γ x t)) t := fun x => (hγ x).2
  have hγU : ∀ x (η : ℝ → ℂ), η 0 = x → (∀ t, HasDerivAt η (Yt (η t)) t) → η = γ x :=
    fun x η h0 hd => (hflow x).unique ⟨h0, hd⟩ (hγ x)
  ------------------------------------------------------------------
  -- Chain rule along solutions
  ------------------------------------------------------------------
  have hchain : ∀ (η : ℝ → ℂ), (∀ t, HasDerivAt η (Yt (η t)) t) → ∀ t,
      η t ∈ closedBall (0 : ℂ) 1 → HasDerivAt (fun s => Q (η s)) (W (η t)) t := by
    intro η hη t ht
    have := (hQd (η t)).comp_hasDerivAt t (hη t)
    rw [hYtY _ ht] at this
    exact this
  have hcontQ : ∀ (η : ℝ → ℂ), (∀ t, HasDerivAt η (Yt (η t)) t) →
      Continuous (fun s => Q (η s)) := fun η hη =>
    hQc.comp (continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt)
  ------------------------------------------------------------------
  -- Backward invariance of `{Q ≤ q}` along `Ỹ`-curves
  ------------------------------------------------------------------
  have hback : ∀ (η : ℝ → ℂ), (∀ t, HasDerivAt η (Yt (η t)) t) → ∀ t t₀, t ≤ t₀ →
      Q (η t₀) ≤ q → Q (η t) ≤ q := by
    intro η hη t t₀ htt hq₀
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]; exact hq₀
    by_contra hcon
    push_neg at hcon
    have := lt_of_le_of_hasDerivWithinAt_pos_at_level (g := fun s => Q (η s)) (q := q) h
      (hcontQ η hη).continuousOn
      (fun u _ hu => ⟨W (η u), (hpos _ hu.le (hQne _ hu)).2.2,
        (hchain η hη u (hNcb _ hu.le)).hasDerivWithinAt⟩) hcon.le
    linarith
  ------------------------------------------------------------------
  -- Curves starting away from `z₀` never reach `z₀`
  ------------------------------------------------------------------
  have hNH : ∀ x, x ≠ z₀ → ∀ t, γ x t ≠ z₀ := by
    intro x hx t h
    have h1 : (fun s => γ x (s + t)) = γ z₀ :=
      hγU z₀ _ (by simpa using h) (fun s => (hγd x (s + t)).comp_add_const s t)
    have h2 : (fun _ : ℝ => z₀) = γ z₀ :=
      hγU z₀ _ rfl (fun s => by rw [hYtz₀]; exact hasDerivAt_const s z₀)
    have h3 := congrFun (h1.trans h2.symm) (-t)
    simp only [neg_add_cancel, hγ0] at h3
    exact hx h3
  ------------------------------------------------------------------
  -- Monotonicity of `Q` along a curve inside `{Q ≤ q}`
  ------------------------------------------------------------------
  have hmono : ∀ x, x ≠ z₀ → ∀ a b, a ≤ b → (∀ t ∈ Icc a b, Q (γ x t) ≤ q) →
      Q (γ x a) ≤ Q (γ x b) := by
    intro x hx a b hab hin
    have hM : MonotoneOn (fun s => Q (γ x s)) (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (f' := fun s => W (γ x s)) (hcontQ _ (hγd x)).continuousOn
      · intro t ht
        exact (hchain _ (hγd x) t (hNcb _ (hin t (interior_subset ht)))).hasDerivWithinAt
      · intro t ht
        exact (hpos _ (hin t (interior_subset ht)) (hNH x hx t)).2.2.le
    exact hM ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  ------------------------------------------------------------------
  -- Compact pieces of `{Q ≤ q}` away from `z₀`, and the time bound
  ------------------------------------------------------------------
  have htime : ∀ δ, 0 < δ → ∃ T : ℝ, ∀ (η : ℝ → ℂ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Icc a b, η t ∈ {z | Q z ≤ q} ∩ {z | δ ≤ Q z}) →
      (∀ t ∈ Icc a b, HasDerivAt (fun s => Q (η s)) (W (η t)) t) → b - a ≤ T := by
    intro δ hδ
    have hK : IsCompact ({z | Q z ≤ q} ∩ {z | δ ≤ Q z}) :=
      hN.inter_right (isClosed_le continuous_const hQc)
    refine exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact hK hQc.continuousOn
      hWc.continuousOn ?_
    intro z hz
    have hz0 : z ≠ z₀ := by
      intro h; have := hz.2; rw [mem_setOf_eq, h, hQ0] at this; linarith
    exact (hpos z hz.1 hz0).2.2
  ------------------------------------------------------------------
  -- (B3) backward convergence to `z₀`
  ------------------------------------------------------------------
  have hconv : ∀ w, Q w ≤ q → w ≠ z₀ → Tendsto (γ w) atBot (𝓝 z₀) := by
    intro w hw hwz
    have hinN : ∀ t ≤ 0, Q (γ w t) ≤ q := fun t ht =>
      hback _ (hγd w) t 0 ht (by rw [hγ0]; exact hw)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set Kε := {z | Q z ≤ q} ∩ {z | ε ≤ dist z z₀} with hKεdef
    have hKε : IsCompact Kε :=
      hN.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    rcases Kε.eq_empty_or_nonempty with hKe | hne
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      by_contra hd
      push_neg at hd
      have : γ w t ∈ Kε := ⟨hinN t ht, hd⟩
      rw [hKe] at this
      exact this
    obtain ⟨m, hmK, hm⟩ := hKε.exists_isMinOn hne hQc.continuousOn
    have hm0 : m ≠ z₀ := by
      intro h; have := hmK.2; rw [mem_setOf_eq, h, dist_self] at this; linarith
    have hδ : 0 < Q m := (hpos m hmK.1 hm0).1
    have hex : ∃ t₁ ≤ (0 : ℝ), Q (γ w t₁) < Q m := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨T, hT⟩ := htime (Q m) hδ
      have := hT (γ w) (-(|T| + 1)) 0 (by linarith [abs_nonneg T])
        (fun t ht => ⟨hinN t ht.2, hcon t ht.2⟩)
        (fun t ht => hchain _ (hγd w) t (hNcb _ (hinN t ht.2)))
      linarith [le_abs_self T]
    obtain ⟨t₁, ht₁0, ht₁⟩ := hex
    filter_upwards [eventually_le_atBot t₁] with t ht
    have hle : Q (γ w t) ≤ Q (γ w t₁) :=
      hmono w hwz t t₁ ht (fun s hs => hinN s (hs.2.trans ht₁0))
    by_contra hd
    push_neg at hd
    have hmem : γ w t ∈ Kε := ⟨hinN t (ht.trans ht₁0), hd⟩
    have := hm hmem
    simp only [mem_setOf_eq] at this
    linarith
  ------------------------------------------------------------------
  -- (B4) forward: the level `q` is reached
  ------------------------------------------------------------------
  have hreach : ∀ w, Q w ≤ q → w ≠ z₀ → ∃ T, 0 ≤ T ∧ Q (γ w T) = q := by
    intro w hw hwz
    have hQw : 0 < Q w := (hpos w hw hwz).1
    have hfwd : ∃ t₁, 0 ≤ t₁ ∧ q ≤ Q (γ w t₁) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨T, hT⟩ := htime (Q w) hQw
      have hin : ∀ t, 0 ≤ t → Q (γ w t) ≤ q := fun t ht => (hcon t ht).le
      have := hT (γ w) 0 (|T| + 1) (by positivity)
        (fun t ht => ⟨hin t ht.1, by
          have := hmono w hwz 0 t ht.1 (fun s hs => hin s hs.1)
          rw [hγ0] at this; exact this⟩)
        (fun t ht => hchain _ (hγd w) t (hNcb _ (hin t ht.1)))
      linarith [le_abs_self T]
    obtain ⟨t₁, ht₁0, ht₁⟩ := hfwd
    have hIVT := intermediate_value_Icc ht₁0 (hcontQ _ (hγd w)).continuousOn
    obtain ⟨T, hT, hTq⟩ := hIVT ⟨by simp only [hγ0]; exact hw, ht₁⟩
    exact ⟨T, hT.1, hTq⟩
  ------------------------------------------------------------------
  -- Forward invariance of `{Q ≥ q}` along `X`-leaves
  ------------------------------------------------------------------
  have hXinv : ∀ (ρ : ℝ → ℂ) (bρ : ℝ),
      (∀ τ ≤ bρ, HasDerivWithinAt ρ (X (ρ τ)) (Set.Iic bρ) τ) →
      ∀ s₀ s, s₀ ≤ s → s ≤ bρ → q ≤ Q (ρ s₀) → q ≤ Q (ρ s) := by
    intro ρ bρ hρ s₀ s hs hsb hq₀
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]; exact hq₀
    have hsub : Icc s₀ s ⊆ Iic bρ := fun u hu => hu.2.trans hsb
    have hρc : ContinuousOn ρ (Icc s₀ s) := fun u hu =>
      ((hρ u (hsub hu)).continuousWithinAt).mono hsub
    refine (lt_of_le_of_hasDerivWithinAt_pos_at_level (g := fun u => Q (ρ u)) h
      (hQc.comp_continuousOn hρc) ?_ hq₀).le
    intro u hu hQu
    refine ⟨fderiv ℝ Q (ρ u) (X (ρ u)), (hpos _ hQu.le (hQne _ hQu)).2.1, ?_⟩
    exact (hQd (ρ u)).comp_hasDerivWithinAt u ((hρ u (hsub hu)).mono hsub)
  ------------------------------------------------------------------
  -- The splice: a `Ỹ`-curve in `{Q ≤ q}` up to `t₀` continues along an `X`-leaf
  ------------------------------------------------------------------
  have hsplice : ∀ (η : ℝ → ℂ), (∀ t, HasDerivAt η (Yt (η t)) t) → ∀ t₀,
      Q (η t₀) = q → ∀ (ρ : ℝ → ℂ) (bρ s₀ : ℝ), s₀ ≤ bρ → ρ s₀ = η t₀ →
      (∀ τ ≤ bρ, HasDerivWithinAt ρ (X (ρ τ)) (Set.Iic bρ) τ) →
      (∀ τ < bρ, ρ τ ∈ ball (0 : ℂ) 1) → ρ bρ ∈ sphere (0 : ℂ) 1 →
      (∀ τ ∈ Icc t₀ (bρ - (s₀ - t₀)), η τ = ρ (τ + (s₀ - t₀))) ∧
      (∀ τ ≤ bρ - (s₀ - t₀), HasDerivWithinAt η (Y (η τ)) (Set.Iic (bρ - (s₀ - t₀))) τ) ∧
      (∀ τ < bρ - (s₀ - t₀), η τ ∈ ball (0 : ℂ) 1) ∧
      η (bρ - (s₀ - t₀)) ∈ sphere (0 : ℂ) 1 := by
    intro η hη t₀ hηq ρ bρ s₀ hs₀ hρs₀ hρd hρb hρs
    set e := s₀ - t₀ with he
    set b := bρ - e with hb
    have ht₀b : t₀ ≤ b := by rw [hb, he]; linarith
    have hQρ : ∀ s ∈ Icc s₀ bρ, q ≤ Q (ρ s) := fun s hs =>
      hXinv ρ bρ hρd s₀ s hs.1 hs.2 (by rw [hρs₀, hηq])
    have hρcb : ∀ s ≤ bρ, ρ s ∈ closedBall (0 : ℂ) 1 := by
      intro s hs
      rcases eq_or_lt_of_le hs with h | h
      · rw [h]; exact sphere_subset_closedBall hρs
      · exact ball_subset_closedBall (hρb s h)
    have hρY : ∀ s ∈ Icc s₀ bρ, X (ρ s) = Yt (ρ s) := fun s hs => by
      rw [hXY _ (hQρ s hs), hYtY _ (hρcb s hs.2)]
    -- uniqueness on `[t₀, b]`
    have heq : EqOn η (fun τ => ρ (τ + e)) (Icc t₀ b) := by
      have hmap : ∀ τ ∈ Icc t₀ b, τ + e ∈ Icc s₀ bρ := fun τ hτ =>
        ⟨by rw [he]; linarith [hτ.1], by rw [hb] at hτ; linarith [hτ.2]⟩
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => Yt) (s := fun _ => Set.univ)
        (K := L) (fun _ _ => hL.lipschitzOnWith)
        (fun t _ => (hη t).continuousAt.continuousWithinAt)
        (fun t _ => (hη t).hasDerivWithinAt) (fun _ _ => trivial) ?_ ?_ (fun _ _ => trivial) ?_
      · intro τ hτ
        have hc : ContinuousWithinAt ρ (Iic bρ) (τ + e) :=
          (hρd _ (hmap τ hτ).2).continuousWithinAt
        exact ContinuousWithinAt.comp (t := Iic bρ) hc
          (continuous_add_right e).continuousWithinAt (fun u hu => (hmap u hu).2)
      · intro τ hτ
        have hlt : τ + e < bρ := by rw [hb] at hτ; linarith [hτ.2]
        have hd : HasDerivAt ρ (X (ρ (τ + e))) (τ + e) :=
          (hρd _ hlt.le).hasDerivAt (Iic_mem_nhds hlt)
        have hd' := hd.comp_add_const τ e
        rw [hρY _ (hmap τ (Ico_subset_Icc_self hτ))] at hd'
        exact hd'.hasDerivWithinAt
      · show η t₀ = ρ (t₀ + e)
        rw [he, add_sub_cancel, hρs₀]
    have hcb : ∀ τ ≤ b, η τ ∈ closedBall (0 : ℂ) 1 := by
      intro τ hτ
      rcases le_or_gt τ t₀ with h | h
      · exact hNcb _ (hback η hη τ t₀ h hηq.le)
      · rw [heq ⟨h.le, hτ⟩]
        exact hρcb _ (by rw [hb] at hτ; linarith)
    refine ⟨fun τ hτ => heq hτ, ?_, ?_, ?_⟩
    · intro τ hτ
      have := hη τ
      rw [hYtY _ (hcb τ hτ)] at this
      exact this.hasDerivWithinAt
    · intro τ hτ
      rcases le_or_gt τ t₀ with h | h
      · exact hN1 (hback η hη τ t₀ h hηq.le)
      · rw [heq ⟨h.le, hτ.le⟩]
        exact hρb _ (by rw [hb] at hτ; linarith)
    · rw [heq ⟨ht₀b, le_rfl⟩]
      have : b + e = bρ := by rw [hb]; ring
      show ρ (b + e) ∈ sphere (0 : ℂ) 1
      rw [this]; exact hρs
  ------------------------------------------------------------------
  -- Main argument
  ------------------------------------------------------------------
  intro z hz hzz₀
  rcases le_or_gt (Q z) q with hQz | hQz
  · -- Case 1: `z` lies in the sublevel set
    obtain ⟨T, hT0, hTq⟩ := hreach z hQz hzz₀
    have hp : γ z T ∈ closedBall (0 : ℂ) 1 := hNcb _ hTq.le
    obtain ⟨ρ, bρ, hbρ, hρ0, -, hρd, hρb, hρs⟩ := hX (γ z T) hp (hQne _ hTq)
    obtain ⟨-, h2, h3, h4⟩ := hsplice (γ z) (hγd z) T hTq ρ bρ 0 hbρ hρ0 hρd hρb hρs
    refine ⟨γ z, bρ - (0 - T), by linarith, hγ0 z, hconv z hQz hzz₀, h2, h3, h4⟩
  · -- Case 2: `z` lies outside the sublevel set
    obtain ⟨ρ, bρ, hbρ, hρ0, hρlim, hρd, hρb, hρs⟩ := hX z hz hzz₀
    have hρc : ContinuousOn ρ (Iic bρ) := fun u hu => (hρd u hu).continuousWithinAt
    -- a time `t₁ ≤ 0` with `Q (ρ t₁) < q`
    have hlim : Tendsto (fun t => Q (ρ t)) atBot (𝓝 0) := by
      have := (hQc.tendsto z₀).comp hρlim
      rw [hQ0] at this
      exact this
    obtain ⟨t₁', ht₁'⟩ := eventually_atBot.mp (hlim.eventually (gt_mem_nhds hq))
    set t₁ := min t₁' 0 with ht₁def
    have ht₁ : Q (ρ t₁) < q := ht₁' t₁ (min_le_left _ _)
    have ht₁0 : t₁ ≤ 0 := min_le_right _ _
    have hcont : ContinuousOn (fun t => Q (ρ t)) (Icc t₁ 0) :=
      hQc.comp_continuousOn (hρc.mono fun u hu => hu.2.trans hbρ)
    obtain ⟨t₂, ht₂, ht₂q⟩ := intermediate_value_Icc ht₁0 hcont
      ⟨ht₁.le, by simp only [hρ0]; exact hQz.le⟩
    set w := ρ t₂ with hw
    have hwq : Q w = q := ht₂q
    have hwz : w ≠ z₀ := hQne _ hwq
    set η : ℝ → ℂ := fun t => γ w (t + (-t₂)) with hηdef
    have hηd : ∀ t, HasDerivAt η (Yt (η t)) t := fun t =>
      (hγd w (t + (-t₂))).comp_add_const t (-t₂)
    have hηt₂ : η t₂ = w := by simp [hηdef, hγ0]
    have hηlim : Tendsto η atBot (𝓝 z₀) :=
      (hconv w hwq.le hwz).comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    obtain ⟨h1, h2, h3, h4⟩ := hsplice η hηd t₂ (by rw [hηt₂, hwq]) ρ bρ t₂
      (ht₂.2.trans hbρ) hηt₂.symm hρd hρb hρs
    have hb : bρ - (t₂ - t₂) = bρ := by ring
    rw [hb] at h1 h2 h3 h4
    refine ⟨η, bρ, hbρ, ?_, hηlim, h2, h3, h4⟩
    rw [h1 0 ⟨ht₂.2, hbρ⟩]
    simp [hρ0]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (X Y : ℂ → ℂ) (hY : ContDiff ℝ 1 Y) (Q : ℂ → ℝ)
    (hQ : ContDiff ℝ 1 Q) (q : ℝ) (hq : 0 < q) (z₀ : ℂ) (hN : IsCompact {z | Q z ≤ q})
    (hN1 : {z | Q z ≤ q} ⊆ ball 0 1) (hQ0 : Q z₀ = 0) (hY0 : Y z₀ = 0)
    (hpos : ∀ z, Q z ≤ q → z ≠ z₀ →
      0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧ 0 < fderiv ℝ Q z (Y z))
    (hXY : ∀ z, q ≤ Q z → X z = Y z)
    (hX : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (X (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (Y (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1 :=
  leavesRadiate_of_eq_off_sublevel_aux X Y hY Q hQ q hq z₀ hN hN1 hQ0 hY0 hpos hXY hX
