-- Prove2me | solution 1 for MarketplaceScalability.foc_output
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:41:32.640273+00:00
-- url     : https://prove2.me/submissions/e5903f14-6ef4-47bc-9dc6-06330f137eed

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model

open MarketplaceScalability

theorem solution (M : Model) {ct : ℝ} (hct : ct ∈ Set.Ioc 0 M.cbar) (Ft : ℝ) :
    M.q ct ∈ M.J ∧
    (1 - M.α) * M.D (M.q ct) = ct ∧
    IsMaxOn (M.sellerProfit ct Ft) M.J (M.q ct) ∧
    ∀ x ∈ M.J, IsMaxOn (M.sellerProfit ct Ft) M.J x → x = M.q ct := by
  obtain ⟨q0, hq0J, hq0⟩ := M.range_foc ct hct
  have hex : ∃ a ∈ M.J, (fun x => (1 - M.α) * M.D x) a = ct := ⟨q0, hq0J, hq0⟩
  have hqJ : M.q ct ∈ M.J := Function.invFunOn_mem hex
  have hfoc : (1 - M.α) * M.D (M.q ct) = ct := Function.invFunOn_eq hex
  set q := M.q ct with hqdef
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hqJ
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  -- D is strictly decreasing on J
  have hDanti : StrictAntiOn M.D (Set.Ioo 0 M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
    · intro x hx
      exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact M.deriv_D_neg x hx
  set g := M.sellerProfit ct Ft with hg
  have hgd : ∀ x ∈ Set.Ioo 0 M.qbar, HasDerivAt g ((1 - M.α) * M.D x - ct) x := by
    intro x hx
    have h := ((((M.hasDerivAt_R x hx).const_mul (1 - M.α)).sub
      ((hasDerivAt_id x).const_mul ct)).sub_const Ft)
    have hfun : g = fun y => (1 - M.α) * M.R y - ct * id y - Ft := by
      funext y; simp [hg, Params.sellerProfit]
    rw [hfun]
    simpa using h
  have hgc : ContinuousOn g (Set.Ioo 0 M.qbar) := fun x hx =>
    (hgd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Ioc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
    · exact hgc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hqJ.2⟩)
    · intro x hx
      rw [interior_Ioc] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hx.1, hx.2.trans hqJ.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hxJ hqJ hx.2
      nlinarith
  have hanti : StrictAntiOn g (Set.Ico q M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico q M.qbar)
    · exact hgc.mono (fun x hx => ⟨lt_of_lt_of_le hqJ.1 hx.1, hx.2⟩)
    · intro x hx
      rw [interior_Ico] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hqJ.1.trans hx.1, hx.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hqJ hxJ hx.1
      nlinarith
  have hstrict : ∀ x ∈ Set.Ioo 0 M.qbar, x ≠ q → g x < g q := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hx.1, h.le⟩ ⟨hqJ.1, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hqJ.2⟩ ⟨h.le, hx.2⟩ h
  have hmax : IsMaxOn g M.J q := by
    intro x hx
    rw [hJ] at hx
    by_cases hxq : x = q
    · rw [hxq]; exact le_refl (g q)
    · exact (hstrict x hx hxq).le
  refine ⟨hJ ▸ hqJ, hfoc, hmax, ?_⟩
  intro x hx hxmax
  rw [hJ] at hx
  by_contra hne
  have h1 := hstrict x hx hne
  have h2 : g q ≤ g x := hxmax (hJ ▸ hqJ)
  linarith
