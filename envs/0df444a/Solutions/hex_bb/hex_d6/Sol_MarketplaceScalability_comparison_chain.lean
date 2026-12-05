-- Prove2me | solution 1 for MarketplaceScalability.comparison_chain
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T10:39:52.684672+00:00
-- url     : https://prove2.me/submissions/3d31a2e0-c9ab-4d61-aec2-9ede880b26fc

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model
import Definitions.hex_4d.hex_2d.Def_MarketplaceScalability_Params_piM
import Definitions.hex_63.hex_bb.Def_MarketplaceScalability_Params_piO
import Definitions.hex_91.hex_f0.Def_MarketplaceScalability_Params_pi

open MarketplaceScalability

namespace MSChain

lemma D_anti (M : Model) : StrictAntiOn M.D M.J := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact M.deriv_D_neg x hx

lemma R_mono (M : Model) : StrictMonoOn M.R M.J := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.hasDerivAt_R x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(M.hasDerivAt_R x hx).deriv]
    exact M.D_pos x hx

lemma q_spec (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    M.q p ∈ M.J ∧ (1 - M.α) * M.D (M.q p) = p := by
  obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
  have hex : ∃ a ∈ M.J, (fun y => (1 - M.α) * M.D y) a = p := ⟨x, hxJ, hx⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

lemma q_anti (M : Model) {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Ioc 0 M.cbar) (h₂ : p₂ ∈ Set.Ioc 0 M.cbar)
    (h : p₁ ≤ p₂) : M.q p₂ ≤ M.q p₁ := by
  obtain ⟨hJ₁, hf₁⟩ := q_spec M h₁
  obtain ⟨hJ₂, hf₂⟩ := q_spec M h₂
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hD := D_anti M hJ₁ hJ₂ hlt
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  nlinarith

lemma piM_le_piO (M : Model) : M.piM ≤ M.piO := by
  have hc : M.cown ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos, (M.cown_lt_c.trans M.c_lt_cbar).le⟩
  have hb : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos.trans (M.cown_lt_c.trans M.c_lt_cbar), le_rfl⟩
  have hq : M.qm ≤ M.qo := q_anti M hc hb (M.cown_lt_c.trans M.c_lt_cbar).le
  have hR : M.R M.qm ≤ M.R M.qo :=
    (R_mono M).monotoneOn (q_spec M hb).1 (q_spec M hc).1 hq
  unfold Params.piM Params.piO
  exact mul_le_mul_of_nonneg_left hR M.alpha_nonneg

lemma bdd (M : Model) : BddAbove (M.pi '' Set.Ioc 0 M.cbar) := by
  have hb : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos.trans (M.cown_lt_c.trans M.c_lt_cbar), le_rfl⟩
  set m := M.qm with hm
  have hmJ : m ∈ M.J := (q_spec M hb).1
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  have hmJ' : m ∈ Set.Ioo 0 M.qbar := hmJ
  -- `y ↦ R y − D(q_m) y` is antitone on `[q_m, q̄)`
  have hanti : AntitoneOn (fun y => M.R y - M.D m * y) (Set.Ico m M.qbar) := by
    have hd : ∀ y ∈ Set.Ico m M.qbar,
        HasDerivAt (fun y => M.R y - M.D m * y) (M.D y - M.D m) y := by
      intro y hy
      have hyJ : y ∈ M.J := ⟨hmJ'.1.trans_le hy.1, hy.2⟩
      have h := (M.hasDerivAt_R y hyJ).sub ((hasDerivAt_id' y).const_mul (M.D m))
      rwa [mul_one] at h
    apply antitoneOn_of_deriv_nonpos (convex_Ico m M.qbar)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact (hd y (Set.Ioo_subset_Ico_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(hd y (Set.Ioo_subset_Ico_self hy)).deriv]
      have hyJ : y ∈ M.J := ⟨hmJ'.1.trans hy.1, hy.2⟩
      linarith [D_anti M hmJ hyJ hy.1]
  refine ⟨M.α * (M.R m + M.D m * M.qbar) + M.cbar * M.qbar, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hxJ, -⟩ := q_spec M hp
  have hxJ' : M.q p ∈ Set.Ioo 0 M.qbar := hxJ
  have hmx : m ≤ M.q p := q_anti M hp hb hp.2
  have h1 := hanti ⟨le_rfl, hmJ'.2⟩ ⟨hmx, hxJ'.2⟩ hmx
  simp only at h1
  have hDm := M.D_pos m hmJ
  have hR : M.R (M.q p) ≤ M.R m + M.D m * M.qbar := by nlinarith [hxJ'.2, hmJ'.1]
  have hα := M.alpha_nonneg
  unfold Params.pi
  have e1 : M.α * M.R (M.q p) ≤ M.α * (M.R m + M.D m * M.qbar) :=
    mul_le_mul_of_nonneg_left hR hα
  have e2 : (p - M.c) * M.q p ≤ M.cbar * M.qbar := by
    have := M.cown_pos; have := M.cown_lt_c
    nlinarith [hp.1, hp.2, hxJ'.1, hxJ'.2]
  linarith

end MSChain

theorem solution (M : Model) {ps : ℝ} (hps : ps ∈ Set.Ioc 0 M.cbar)
    (_hcut : M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) :
    sSup (M.pi '' Set.Ioc 0 ps) - M.piO ≤ sSup (M.pi '' Set.Ioc 0 M.cbar) - M.piM ∧
    sSup (M.pi '' Set.Ioc 0 ps) - sSup (M.pi '' Set.Ioc 0 M.cbar) ≤ 0 ∧
    0 ≤ M.piO - M.piM := by
  have h2 : sSup (M.pi '' Set.Ioc 0 ps) ≤ sSup (M.pi '' Set.Ioc 0 M.cbar) :=
    csSup_le_csSup (MSChain.bdd M) ⟨M.pi ps, ps, ⟨hps.1, le_rfl⟩, rfl⟩
      (Set.image_mono (Set.Ioc_subset_Ioc_right hps.2))
  have h3 := MSChain.piM_le_piO M
  refine ⟨by linarith, by linarith, by linarith⟩
