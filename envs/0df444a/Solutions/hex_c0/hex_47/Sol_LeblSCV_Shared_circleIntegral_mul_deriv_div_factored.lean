-- Prove2me | solution 1 for LeblSCV.Shared.circleIntegral_mul_deriv_div_factored
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:49.23724+00:00
-- url     : https://prove2.me/submissions/97620d3e-db99-4485-a747-c93d0a4e8616

import Mathlib

open Polynomial Metric Filter Topology Set Real

namespace F4Aux

/-- factor out a zero of finite order globally on an open set. -/
lemma factor_out {B : Set ℂ} {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h B) {α : ℂ}
    (hα : α ∈ B) {m : ℕ} (hm : analyticOrderAt h α = m) :
    ∃ h1 : ℂ → ℂ, AnalyticOnNhd ℂ h1 B ∧ h1 α ≠ 0 ∧ ∀ w ∈ B, h w = (w - α) ^ m * h1 w := by
  obtain ⟨g, hg, hgα, hev⟩ := (hh α hα).analyticOrderAt_eq_natCast.1 hm
  classical
  let h1 : ℂ → ℂ := fun w => if w = α then g α else h w / (w - α) ^ m
  have heq : h1 =ᶠ[𝓝 α] g := by
    filter_upwards [hev] with w hw
    by_cases hwα : w = α
    · subst hwα; simp [h1]
    · simp only [h1, if_neg hwα, hw, smul_eq_mul]
      have : (w - α) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwα)
      field_simp
  refine ⟨h1, fun w hw => ?_, by simp [h1, hgα], fun w hw => ?_⟩
  · by_cases hwα : w = α
    · subst hwα; exact hg.congr heq.symm
    · have : h1 =ᶠ[𝓝 w] fun v => h v / (v - α) ^ m := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hwα] with v hv
        simp [h1, show v ≠ α from hv]
      refine AnalyticAt.congr ?_ this.symm
      exact (hh w hw).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hwα))
  · by_cases hwα : w = α
    · subst hwα
      have := hev.self_of_nhds
      simp only [h1, if_pos rfl, smul_eq_mul] at this ⊢
      exact this
    · simp only [h1, if_neg hwα]
      have : (w - α) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwα)
      field_simp

lemma order_ne_top_of_ne_zero {B : Set ℂ} (hB : IsPreconnected B) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h B) {a : ℂ} (ha : a ∈ B) (hha : h a ≠ 0) {w : ℂ} (hw : w ∈ B) :
    analyticOrderAt h w ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hw htop
  exact hha (this ha)

lemma zeros_finite {B K : Set ℂ} (hB : IsPreconnected B) (hK : IsCompact K) (hKB : K ⊆ B)
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h B) {a : ℂ} (ha : a ∈ B) (hha : h a ≠ 0) :
    {w ∈ K | h w = 0}.Finite := by
  by_contra hinf
  obtain ⟨z, hzK, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  have hfreq : ∃ᶠ v in 𝓝[≠] z, h v = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun v hv => hv.2
  have := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero hB (hKB hzK) hfreq
  exact hha (this ha)

lemma factor_finset {B K : Set ℂ} (hBc : IsPreconnected B) (hKB : K ⊆ B) {a : ℂ}
    (haB : a ∈ B) :
    ∀ (S : Finset ℂ) (h : ℂ → ℂ), AnalyticOnNhd ℂ h B → h a ≠ 0 → (∀ w ∈ K, h w = 0 → w ∈ S) →
    ∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ α ∈ s, α ∈ K) ∧ AnalyticOnNhd ℂ g B ∧
      (∀ w ∈ K, g w ≠ 0) ∧ g a ≠ 0 ∧
      ∀ w ∈ B, h w = (s.map (fun α => w - α)).prod * g w := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro h hh ha hz
    exact ⟨0, h, by simp, hh, fun w hw hw0 => by simpa using hz w hw hw0, ha, fun w _ => by simp⟩
  | insert α S hαS ih =>
    intro h hh ha hz
    by_cases hαz : α ∈ K ∧ h α = 0
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
        (order_ne_top_of_ne_zero hBc hh haB ha (hKB hαz.1))
      obtain ⟨h1, hh1, hh1α, hfac⟩ := factor_out hh (hKB hαz.1) hm.symm
      have h1a : h1 a ≠ 0 := by
        intro e; apply ha; rw [hfac a haB, e, mul_zero]
      obtain ⟨s, g, hs, hg, hgK, hga, hfac2⟩ := ih h1 hh1 h1a (fun w hw hw0 => by
        have hwα : w ≠ α := fun e => hh1α (e ▸ hw0)
        have : h w = 0 := by rw [hfac w (hKB hw), hw0, mul_zero]
        rcases Finset.mem_insert.1 (hz w hw this) with e | e
        · exact absurd e hwα
        · exact e)
      refine ⟨Multiset.replicate m α + s, g, ?_, hg, hgK, hga, fun w hw => ?_⟩
      · intro β hβ
        rcases Multiset.mem_add.1 hβ with hβ | hβ
        · rw [Multiset.eq_of_mem_replicate hβ]; exact hαz.1
        · exact hs β hβ
      · rw [hfac w hw, hfac2 w hw, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate]
        ring
    · exact ih h hh ha (fun w hw hw0 => by
        rcases Finset.mem_insert.1 (hz w hw hw0) with e | e
        · subst e; exact absurd ⟨hw, hw0⟩ hαz
        · exact e)

/-- A holomorphic function on a disc `|w| < R`, nonvanishing on the circle `|w| = ρ < R`, is a
product of the linear factors of its zeros in `|w| < ρ` and a function nonvanishing on `|w| ≤ ρ`. -/
theorem factor_disc {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 R)) (hne : ∀ w ∈ sphere (0 : ℂ) ρ, h w ≠ 0) :
    ∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ α ∈ s, α ∈ ball (0 : ℂ) ρ) ∧
      DifferentiableOn ℂ g (ball 0 R) ∧ (∀ w ∈ closedBall (0 : ℂ) ρ, g w ≠ 0) ∧
      ∀ w ∈ ball (0 : ℂ) R, h w = (s.map (fun α => w - α)).prod * g w := by
  have hKB : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hha : AnalyticOnNhd ℂ h (ball 0 R) := hh.analyticOnNhd isOpen_ball
  have ha : ((ρ : ℂ)) ∈ sphere (0 : ℂ) ρ := by simp [abs_of_pos hρ]
  have haB : ((ρ : ℂ)) ∈ ball (0 : ℂ) R := hKB (sphere_subset_closedBall ha)
  have hfin := zeros_finite (convex_ball (0 : ℂ) R).isPreconnected (isCompact_closedBall 0 ρ) hKB
    hha haB (hne _ ha)
  obtain ⟨s, g, hs, hg, hgK, _, hfac⟩ := factor_finset (convex_ball (0 : ℂ) R).isPreconnected hKB
    haB hfin.toFinset h hha (hne _ ha) (fun w hw hw0 => by
      rw [Set.Finite.mem_toFinset]; exact ⟨hw, hw0⟩)
  refine ⟨s, g, fun α hα => ?_, hg.differentiableOn, hgK, hfac⟩
  have hαK := hs α hα
  have h0 : h α = 0 := by
    rw [hfac α (hKB hαK)]
    have : (s.map (fun β => α - β)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, sub_self α⟩)
    rw [this, zero_mul]
  rw [mem_ball_zero_iff]
  rcases (mem_closedBall_zero_iff.1 hαK).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd h0 (hne α (by simpa using h1))

lemma prodLin_differentiable (t : Multiset ℂ) :
    Differentiable ℂ (fun w : ℂ => (t.map (fun α => w - α)).prod) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_id.sub_const α).mul ih

lemma prodLin_ne_zero {t : Multiset ℂ} {ρ : ℝ} (ht : ∀ α ∈ t, α ∈ ball (0 : ℂ) ρ) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) ρ) : (t.map (fun α => w - α)).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h
  have := ht α hα
  rw [sub_eq_zero] at e
  subst e
  simp at hw this
  linarith

/-- Argument principle with a holomorphic weight, for an explicitly factored function. -/
theorem arg_principle {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hgK : ∀ w ∈ closedBall (0 : ℂ) ρ, g w ≠ 0)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) :
    ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ ball (0 : ℂ) ρ) →
      (∮ ζ in C(0, ρ), φ ζ * deriv (fun w => (s.map (fun α => w - α)).prod * g w) ζ /
        ((s.map (fun α => ζ - α)).prod * g ζ)) = 2 * π * Complex.I * (s.map φ).sum := by
  have hKB : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hsph : sphere (0 : ℂ) ρ ⊆ ball 0 R := sphere_subset_closedBall.trans hKB
  have hHd : ∀ t : Multiset ℂ, DifferentiableOn ℂ
      (fun w => (t.map (fun α => w - α)).prod * g w) (ball 0 R) := fun t =>
    (prodLin_differentiable t).differentiableOn.mul hg
  have hHcont : ∀ t : Multiset ℂ, (∀ α ∈ t, α ∈ ball (0 : ℂ) ρ) → ContinuousOn
      (fun ζ => φ ζ * deriv (fun w => (t.map (fun α => w - α)).prod * g w) ζ /
        ((t.map (fun α => ζ - α)).prod * g ζ)) (sphere (0 : ℂ) ρ) := by
    intro t ht
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (hφ.continuousOn.mono hsph).mul (((hHd t).deriv isOpen_ball).continuousOn.mono hsph)
    · exact (hHd t).continuousOn.mono hsph
    · intro w hw
      exact mul_ne_zero (prodLin_ne_zero ht hw) (hgK w (sphere_subset_closedBall hw))
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.sum_zero, mul_zero]
    apply DiffContOnCl.circleIntegral_eq_zero hρ.le
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ.ne']
    refine DifferentiableOn.div ((hφ.mono hKB).mul ((hg.deriv isOpen_ball).mono hKB))
      (hg.mono hKB) hgK
  | cons α t ih =>
    intro hs
    have hα : α ∈ ball (0 : ℂ) ρ := hs α (Multiset.mem_cons_self α t)
    have ht : ∀ β ∈ t, β ∈ ball (0 : ℂ) ρ := fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
    have heqOn : EqOn (fun ζ => φ ζ * deriv (fun w => ((α ::ₘ t).map (fun α => w - α)).prod * g w) ζ /
        (((α ::ₘ t).map (fun α => ζ - α)).prod * g ζ))
        (fun ζ => (ζ - α)⁻¹ • φ ζ + φ ζ * deriv (fun w => (t.map (fun α => w - α)).prod * g w) ζ /
          ((t.map (fun α => ζ - α)).prod * g ζ)) (sphere (0 : ℂ) ρ) := by
      intro ζ hζ
      have hζB : ζ ∈ ball (0 : ℂ) R := hsph hζ
      have hHt : HasDerivAt (fun w => (t.map (fun α => w - α)).prod * g w)
          (deriv (fun w => (t.map (fun α => w - α)).prod * g w) ζ) ζ :=
        ((hHd t).differentiableAt (isOpen_ball.mem_nhds hζB)).hasDerivAt
      have hder : deriv (fun w => ((α ::ₘ t).map (fun α => w - α)).prod * g w) ζ =
          (t.map (fun α => ζ - α)).prod * g ζ +
            (ζ - α) * deriv (fun w => (t.map (fun α => w - α)).prod * g w) ζ := by
        have : (fun w => ((α ::ₘ t).map (fun α => w - α)).prod * g w) =
            fun w => (w - α) * ((t.map (fun α => w - α)).prod * g w) := by
          funext w; simp only [Multiset.map_cons, Multiset.prod_cons]; ring
        rw [this]
        have := ((hasDerivAt_id ζ).sub_const α).mul hHt
        simp only [id, one_mul] at this
        exact this.deriv
      have hne1 : ζ - α ≠ 0 := by
        intro e; rw [sub_eq_zero] at e; subst e
        simp at hζ hα; linarith
      have hne2 : (t.map (fun α => ζ - α)).prod * g ζ ≠ 0 :=
        mul_ne_zero (prodLin_ne_zero ht hζ) (hgK ζ (sphere_subset_closedBall hζ))
      have hA : (t.map (fun α => ζ - α)).prod ≠ 0 := prodLin_ne_zero ht hζ
      have hG : g ζ ≠ 0 := hgK ζ (sphere_subset_closedBall hζ)
      simp only
      rw [hder]
      simp only [Multiset.map_cons, Multiset.prod_cons, smul_eq_mul]
      generalize (t.map (fun α => ζ - α)).prod = A at hA ⊢
      generalize deriv (fun w => (t.map (fun α => w - α)).prod * g w) ζ = D
      field_simp
    rw [circleIntegral.integral_congr hρ.le heqOn]
    have hi1 : CircleIntegrable (fun ζ => (ζ - α)⁻¹ • φ ζ) 0 ρ := by
      refine ContinuousOn.circleIntegrable hρ.le ?_
      refine ContinuousOn.smul (f := fun ζ : ℂ => (ζ - α)⁻¹) ?_ (hφ.continuousOn.mono hsph)
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ e => ?_
      simp only [Pi.sub_apply, id] at e
      rw [sub_eq_zero] at e; subst e
      simp at hζ hα; linarith
    rw [circleIntegral.integral_add hi1 ((hHcont t ht).circleIntegrable hρ.le), ih ht,
      (hφ.mono hKB).circleIntegral_sub_inv_smul hα, Multiset.map_cons, Multiset.sum_cons,
      smul_eq_mul]
    ring

end F4Aux

theorem solution {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {g φ : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hgK : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, g w ≠ 0)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) (s : Multiset ℂ)
    (hs : ∀ α ∈ s, α ∈ Metric.ball (0 : ℂ) ρ) :
    (∮ ζ in C(0, ρ), φ ζ * deriv (fun w => (s.map (fun α => w - α)).prod * g w) ζ /
      ((s.map (fun α => ζ - α)).prod * g ζ)) = 2 * Real.pi * Complex.I * (s.map φ).sum :=
  F4Aux.arg_principle hρ hρR hg hgK hφ s hs
