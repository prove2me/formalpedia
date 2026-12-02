-- Prove2me | solution 1 for ScatPoly.Construction.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:23:22.998994+00:00
-- url     : https://prove2.me/submissions/a6ca74da-85a4-4e4b-b163-41e38a522d5b

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model
import Theorems.hex_5f.hex_c5.Thm_ScatPoly_Construction_proposition_3_2

namespace ScatPsiCore

variable {F : Type*} [Field F]

theorem core (s c si : F →+* F) (h : F)
    (hssi : ∀ x, s (si x) = x) (hsis : ∀ x, si (s x) = x)
    (hcc : ∀ x, c (c x) = x) (hcs : ∀ x, c (s x) = s (c x)) (hcsi : ∀ x, c (si x) = si (c x))
    (hch : c h * h = -1) (hnu : s h * si h ≠ 1)
    (hfix : ∀ x, s x = x → c x = x)
    (hpar : ∀ w, s (s w) = w → c w = w ∨ c w = s w)
    (two : (2:F) ≠ 0)
    (γ x : F) (hx : x ≠ 0)
    (hΨ : s (γ*x) + c (si (γ*x)) + h * s h * c (s (γ*x)) + h / si h * si (γ*x)
          = γ * (s x + c (si x) + h * s h * c (s x) + h / si h * si x)) :
    s γ = γ := by
  have h0 : h ≠ 0 := by rintro rfl; simp at hch
  have ch : c h = -1/h := by field_simp; linear_combination hch
  have h1 : s h ≠ 0 := (map_ne_zero s).2 h0
  have hm : si h ≠ 0 := (map_ne_zero si).2 h0
  have h2 : s (s h) ≠ 0 := (map_ne_zero s).2 h1
  have hm2 : si (si h) ≠ 0 := (map_ne_zero si).2 hm
  have hnu' : s h * si h - 1 ≠ 0 := sub_ne_zero.2 hnu
  have hsnu : s (s h) * h - 1 ≠ 0 := by
    intro H
    apply hnu'
    have := congrArg si H
    simpa [hsis] using this
  have nz1 : -1 + h * s (s h) ≠ 0 := by intro H; apply hsnu; linear_combination H
  have nz2 : -1 + s (s h) * h ≠ 0 := by intro H; apply hsnu; linear_combination H
  have nz3 : 1 - h * s (s h) ≠ 0 := by intro H; apply hsnu; linear_combination -H
  have nz4 : 1 - s (s h) * h ≠ 0 := by intro H; apply hsnu; linear_combination -H
  have nz5 : -1 + si h * s h ≠ 0 := by intro H; apply hnu'; linear_combination H
  have nz6 : -1 + s h * si h ≠ 0 := by intro H; apply hnu'; linear_combination H
  have nz7 : 1 - si h * s h ≠ 0 := by intro H; apply hnu'; linear_combination -H
  have nz8 : 1 - s h * si h ≠ 0 := by intro H; apply hnu'; linear_combination -H
  have nz9 : si h * s h - 1 ≠ 0 := by intro H; apply hnu'; linear_combination H
  have nz10 : h * s (s h) - 1 ≠ 0 := by intro H; apply hsnu; linear_combination H
  -- constants
  obtain ⟨α, hα⟩ : ∃ α : F, α = h * si h := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : F, β = h / s h := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : F, r = 1 / (s h * si h) := ⟨_, rfl⟩
  have hα0 : α ≠ 0 := by rw [hα]; exact mul_ne_zero h0 hm
  have hβ0 : β ≠ 0 := by rw [hβ]; exact div_ne_zero h0 h1
  have hr0 : r ≠ 0 := by rw [hr]; exact one_div_ne_zero (mul_ne_zero h1 hm)
  have hcα : c α = 1 / α := by
    rw [hα]; simp only [map_mul, hcsi, ch, map_div₀, map_neg, map_one]
    field_simp
  have hcβ : c β = 1 / β := by
    rw [hβ]; simp only [map_div₀, hcs, ch, map_neg, map_one]
    field_simp
  have hcr : c r = 1 / r := by
    rw [hr]; simp only [map_div₀, map_mul, hcs, hcsi, ch, map_neg, map_one]
    field_simp
  have hαβ : α - β ≠ 0 := by
    have : α - β = h / s h * (s h * si h - 1) := by
      rw [hα, hβ]; field_simp
    rw [this]; exact mul_ne_zero (div_ne_zero h0 h1) hnu'
  have hr1 : 1 - r ≠ 0 := by
    have : 1 - r = (s h * si h - 1) / (s h * si h) := by
      rw [hr]; field_simp
    rw [this]; exact div_ne_zero hnu' (mul_ne_zero h1 hm)
  have hcαβ : c α - c β ≠ 0 := by
    rw [hcα, hcβ, div_sub_div _ _ hα0 hβ0]
    refine div_ne_zero ?_ (mul_ne_zero hα0 hβ0)
    intro H; apply hαβ; linear_combination -H
  have hβα : β - α ≠ 0 := by intro H; apply hαβ; linear_combination -H
  have hr1' : -1 + r ≠ 0 := by intro H; apply hr1; linear_combination -H
  have hr1'' : r - 1 ≠ 0 := by intro H; apply hr1; linear_combination -H
  -- decomposition of x
  obtain ⟨x1, x2, hxx, hx1, hx2⟩ : ∃ x1 x2 : F, x = x1 + x2 ∧ c x1 = -x1 / α ∧ c x2 = -x2 / β := by
    refine ⟨α * (x + β * c x) / (α - β), x - α * (x + β * c x) / (α - β), by ring, ?_, ?_⟩
    · simp only [map_div₀, map_mul, map_add, map_sub, hcc, hcα, hcβ]
      field_simp
      ring
    · simp only [map_div₀, map_mul, map_add, map_sub, hcc, hcα, hcβ]
      field_simp
      ring
  -- decomposition of γ
  have hcr1 : 1 - c r ≠ 0 := by
    rw [hcr, one_sub_div hr0]; exact div_ne_zero (by intro H; apply hr1; linear_combination -H) hr0
  obtain ⟨l, a, hγ, hl, ha⟩ : ∃ l a : F, γ = l + a ∧ c l = l ∧ c a = r * a := by
    refine ⟨γ - (γ - c γ) / (1 - r), (γ - c γ) / (1 - r), by ring, ?_, ?_⟩
    · simp only [map_div₀, map_sub, map_one, hcc]
      rw [hcr]
      field_simp
      ring
    · simp only [map_div₀, map_sub, map_one, hcc]
      rw [hcr]
      field_simp
      ring
  -- the maps L and M
  obtain ⟨Lf, hLf⟩ : ∃ L : F → F, ∀ y, L y = s (y + α * c y) := ⟨_, fun _ => rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ M : F → F, ∀ y, M y = si (c y + s h / h * y) := ⟨_, fun _ => rfl⟩
  have hpsi : ∀ y, s y + c (si y) + h * s h * c (s y) + h / si h * si y = Lf y + Mf y := by
    intro y
    rw [hLf, hMf, hα]
    simp only [map_add, map_mul, map_div₀, hssi, hsis, hcs, hcsi]
    ring
  have hLadd : ∀ y z, Lf (y + z) = Lf y + Lf z := by
    intro y z; simp only [hLf, map_add, mul_add]; ring
  have hMadd : ∀ y z, Mf (y + z) = Mf y + Mf z := by
    intro y z; simp only [hMf, map_add, map_mul]; ring
  have hLk : ∀ k y, c k = k → Lf (k * y) = s k * Lf y := by
    intro k y hk; simp only [hLf, map_add, map_mul, hk]; ring
  have hMk : ∀ k y, c k = k → Mf (k * y) = si k * Mf y := by
    intro k y hk; simp only [hMf, map_add, map_mul, hk]; ring
  obtain ⟨e, he⟩ : ∃ e : F, e = 1 / (s h * h) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : F, f = si h / h := ⟨_, rfl⟩
  have hcL : ∀ y, c (Lf y) = e * Lf y := by
    intro y
    rw [hLf, hcs]
    simp only [map_add, map_mul, hcc, hcα]
    rw [hα, he]
    simp only [map_add, map_mul, map_div₀, map_one, hssi]
    field_simp
    ring
  have hcM : ∀ y, c (Mf y) = f * Mf y := by
    intro y
    rw [hMf, hcsi]
    simp only [map_add, map_mul, map_div₀, hcc, hcs, ch, map_neg, map_one]
    rw [hf]
    simp only [map_add, map_mul, map_div₀, hsis]
    field_simp
    ring
  have hrf : r * f = e := by
    rw [hr, hf, he]; field_simp
  have hef : e - f ≠ 0 := by
    have : e - f = (1 - s h * si h) / (s h * h) := by
      rw [he, hf]; field_simp
    rw [this]
    exact div_ne_zero (by intro H; apply hnu'; linear_combination -H) (mul_ne_zero h1 h0)
  have hαr : α * r = β := by
    rw [hα, hr, hβ]; field_simp
  -- kernels
  have hLx1 : Lf x1 = 0 := by
    rw [hLf, hx1]; field_simp; simp
  have hMx2 : Mf x2 = 0 := by
    rw [hMf, hx2, hβ]; field_simp; simp
  have hLax2 : Lf (a * x2) = 0 := by
    rw [hLf, map_mul, ha, hx2]
    have : a * x2 + α * (r * a * (-x2 / β)) = 0 := by
      rw [show α * (r * a * (-x2 / β)) = -(α * r) * a * x2 / β by ring, hαr]
      field_simp; ring
    rw [this, map_zero]
  obtain ⟨b, hb⟩ : ∃ b : F, b = -r * a := ⟨_, rfl⟩
  have hcb : c b = -a := by
    rw [hb, map_mul, map_neg, hcr, ha]; field_simp
  have hMbx1 : Mf (b * x1) = 0 := by
    rw [hMf, map_mul, hcb, hx1, hb]
    have : -a * (-x1 / α) + s h / h * (-r * a * x1) = 0 := by
      rw [hα, hr]; field_simp; ring
    rw [this, map_zero]
  obtain ⟨l', hl'⟩ : ∃ l' : F, l' = l + (1 + r) * a := ⟨_, rfl⟩
  have hcl' : c l' = l' := by
    rw [hl', map_add, map_mul, map_add, map_one, hl, hcr, ha]; field_simp; ring
  have hγ' : γ = l' + b := by rw [hγ, hl', hb]; ring
  -- the equation, split into eigencomponents
  rw [hpsi, hpsi] at hΨ
  have hLγ : Lf (γ * x) = s l * Lf x2 + Lf (a * x1) := by
    rw [show γ * x = l * x1 + l * x2 + a * x1 + a * x2 by rw [hγ, hxx]; ring]
    simp only [hLadd, hLk _ _ hl, hLx1, hLax2]; ring
  have hMγ : Mf (γ * x) = si l' * Mf x1 + Mf (b * x2) := by
    rw [show γ * x = l' * x1 + l' * x2 + b * x1 + b * x2 by rw [hγ', hxx]; ring]
    simp only [hMadd, hMk _ _ hcl', hMx2, hMbx1]; ring
  have hLx : Lf x = Lf x2 := by rw [hxx, hLadd, hLx1, zero_add]
  have hMx : Mf x = Mf x1 := by rw [hxx, hMadd, hMx2, add_zero]
  rw [hLγ, hMγ, hLx, hMx] at hΨ
  have hsum : (Lf (a * x1) - a * Mf x1 + (s l - l') * Lf x2)
      + (si l' * Mf x1 + Mf (b * x2) - b * Lf x2 - l * Mf x1) = 0 := by
    linear_combination hΨ + Lf x2 * hγ' + Mf x1 * hγ
  have hcP1 : c (Lf (a * x1) - a * Mf x1 + (s l - l') * Lf x2)
      = e * (Lf (a * x1) - a * Mf x1 + (s l - l') * Lf x2) := by
    simp only [map_add, map_sub, map_mul, hcL, hcM, ha, hcs, hl, hcl']
    rw [← hrf]; ring
  have hcP2 : c (si l' * Mf x1 + Mf (b * x2) - b * Lf x2 - l * Mf x1)
      = f * (si l' * Mf x1 + Mf (b * x2) - b * Lf x2 - l * Mf x1) := by
    simp only [map_add, map_sub, map_mul, hcL, hcM, hcb, hcsi, hl, hcl']
    rw [hb, ← hrf]; ring
  have hP1 : Lf (a * x1) - a * Mf x1 + (s l - l') * Lf x2 = 0 := by
    have h2' := congrArg c hsum
    rw [map_add, hcP1, hcP2, map_zero] at h2'
    have : (e - f) * (Lf (a * x1) - a * Mf x1 + (s l - l') * Lf x2) = 0 := by
      linear_combination h2' - f * hsum
    rcases mul_eq_zero.1 this with H | H
    · exact absurd H hef
    · exact H
  have hP2 : si l' * Mf x1 + Mf (b * x2) - b * Lf x2 - l * Mf x1 = 0 := by
    linear_combination hsum - hP1
  -- explicit forms
  obtain ⟨g, hg⟩ : ∃ g : F, g = s h / h - 1 / α := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : F, w = 1 - s h * si h := ⟨_, rfl⟩
  have hrw : r * w = r - 1 := by rw [hr, hw]; field_simp
  have hLax1 : Lf (a * x1) = s (a * x1 * (1 - r)) := by
    rw [hLf, map_mul, ha, hx1]; congr 1; field_simp; ring
  have hMx1' : Mf x1 = si (x1 * g) := by
    rw [hMf, hx1, hg]; congr 1; ring
  have hLx2' : Lf x2 = s (x2 * w) := by
    rw [hLf, hx2, hw]; congr 1; rw [hα, hβ]; field_simp; ring
  have hMbx2 : Mf (b * x2) = si (a * x2 * g) := by
    rw [hMf, map_mul, hcb, hx2, hb, hg]; congr 1; rw [hα, hβ, hr]; field_simp; ring
  rw [hLax1, hMx1', hLx2'] at hP1
  rw [hMx1', hMbx2, hLx2'] at hP2
  have hsP2 := congrArg s hP2
  simp only [map_add, map_sub, map_mul, hssi, map_zero] at hsP2
  obtain ⟨Z, hZ⟩ : ∃ Z : F, Z = x1 * si (x1 * g) - x2 * s (x2 * w) := ⟨_, rfl⟩
  have hsb : s b = -(s r * s a) := by rw [hb, map_mul, map_neg]; ring
  have hsrw : s r * s w = s r - 1 := by
    have := congrArg s hrw; simpa [map_mul, map_sub, map_one] using this
  have key : s a * s (1 - r) * s Z = a * g * Z := by
    rw [hZ]
    simp only [map_add, map_sub, map_mul, map_one, hssi] at hP1 hsP2 ⊢
    rw [hsb] at hsP2
    linear_combination (x1 * g) * hP1 + (s x2 * s w) * hsP2 + (-(s a * s (s x2) * s (s w) * s x2)) * hsrw
  have hg0 : g ≠ 0 := by
    have : g = (s h * si h - 1) / (h * si h) := by rw [hg, hα]; field_simp
    rw [this]; exact div_ne_zero hnu' (mul_ne_zero h0 hm)
  have hw0 : w ≠ 0 := by
    rw [hw]; intro H; apply hnu'; linear_combination -H
  have hsr1 : s (1 - r) ≠ 0 := (map_ne_zero s).2 hr1
  have hcg : c g = h / s h - α := by
    rw [hg, hα]; simp only [map_sub, map_div₀, map_mul, map_one, hcs, hcsi, ch, map_neg]
    field_simp
  have hcw : c w = 1 - 1 / (s h * si h) := by
    rw [hw]; simp only [map_sub, map_mul, map_one, hcs, hcsi, ch, map_div₀, map_neg]
    field_simp
  -- Step A: a = 0
  have ha0 : a = 0 := by
    by_cases hZ0 : Z = 0
    · exfalso
      by_cases hx20 : x2 = 0
      · have : x1 * si (x1 * g) = 0 := by rw [← hZ0, hZ, hx20]; ring
        rcases mul_eq_zero.1 this with H | H
        · apply hx; rw [hxx, H, hx20, add_zero]
        · rw [map_eq_zero_iff si (RingHom.injective si)] at H
          rcases mul_eq_zero.1 H with H | H
          · apply hx; rw [hxx, H, hx20, add_zero]
          · exact hg0 H
      · obtain ⟨Yc, hYc⟩ : ∃ Yc : F, Yc = -si h * s (1 - s h * si h) / (1 - s h * si h) := ⟨_, rfl⟩
        have hnu1 : 1 - s h * si h ≠ 0 := by intro H; apply hnu'; linear_combination -H
        have hsnu1 : 1 - s (s h) * h ≠ 0 := by intro H; apply hsnu; linear_combination -H
        have hYc0 : Yc ≠ 0 := by
          rw [hYc]
          simp only [map_sub, map_one, map_mul, hssi]
          exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hm) hsnu1) hnu1
        have hsx2 : s x2 ≠ 0 := (map_ne_zero s).2 hx20
        obtain ⟨ω, hω⟩ : ∃ ω : F, ω = x1 / (s x2 * Yc) := ⟨_, rfl⟩
        have hsZ : s x1 * x1 * g = s x2 * s (s x2) * s (s w) := by
          have := congrArg s hZ
          rw [hZ0, map_zero] at this
          simp only [map_sub, map_mul, hssi] at this
          linear_combination -this
        have hωω : ω * s ω = -1 := by
          have hss2 : s (s x2) ≠ 0 := (map_ne_zero s).2 hsx2
          have hsYc : s Yc ≠ 0 := (map_ne_zero s).2 hYc0
          have hid : g * Yc * s Yc = - s (s w) := by
            rw [hg, hYc, hw, hα]
            simp only [map_sub, map_one, map_mul, map_div₀, map_neg, hssi]
            have hsnu2 : 1 - s (s (s h)) * s h ≠ 0 := by
              intro H; apply hsnu1
              have := congrArg si H
              simp only [map_sub, map_one, map_mul, hsis, map_zero] at this
              linear_combination this
            have hsnu1' : 1 - h * s (s h) ≠ 0 := by intro H; apply hsnu1; linear_combination H
            have hsnu2' : 1 - s h * s (s (s h)) ≠ 0 := by intro H; apply hsnu2; linear_combination H
            have hnu1' : 1 - si h * s h ≠ 0 := by intro H; apply hnu1; linear_combination H
            field_simp
            ring
          rw [hω, map_div₀, map_mul, div_mul_div_comm, div_eq_iff (by
            exact mul_ne_zero (mul_ne_zero hsx2 hYc0) (mul_ne_zero hss2 hsYc))]
          apply mul_left_cancel₀ hg0
          linear_combination hsZ + (s x2 * s (s x2)) * hid
        have hω0 : ω ≠ 0 := by
          intro H
          have : (0:F) = -1 := by rw [← hωω, H, zero_mul]
          exact one_ne_zero (by linear_combination this)
        have hcω : c ω = -ω := by
          have hnu1' : 1 - si h * s h ≠ 0 := by intro H; apply hnu1; linear_combination H
          have hsnu1' : 1 - h * s (s h) ≠ 0 := by intro H; apply hsnu1; linear_combination H
          have hsx2' : s x2 ≠ 0 := hsx2
          rw [hω, hYc]
          simp only [map_div₀, map_mul, map_neg, map_sub, map_one, hcs, hcsi, hx1, hx2, ch, hssi]
          rw [hα, hβ]
          simp only [map_div₀, map_mul, map_neg, map_sub, map_one, hssi]
          field_simp
          ring
        have hssω : s (s ω) = ω := by
          have h1' := congrArg s hωω
          simp only [map_mul, map_neg, map_one] at h1'
          have hsω0 : s ω ≠ 0 := (map_ne_zero s).2 hω0
          apply mul_left_cancel₀ hsω0
          linear_combination h1' - hωω
        rcases hpar ω hssω with H | H
        · rw [hcω] at H
          apply hω0
          have : (2:F) * ω = 0 := by linear_combination -H
          exact (mul_eq_zero.1 this).resolve_left two
        · rw [hcω] at H
          have hsq : (ω - 1) * (ω + 1) = 0 := by rw [← H] at hωω; linear_combination -hωω
          have hsω : s ω = ω := by
            rcases mul_eq_zero.1 hsq with H1 | H1
            · rw [show ω = 1 by linear_combination H1, map_one]
            · rw [show ω = -1 by linear_combination H1, map_neg, map_one]
          apply hω0
          have : (2:F) * ω = 0 := by linear_combination -(H.trans hsω)
          exact (mul_eq_zero.1 this).resolve_left two
    · obtain ⟨k0, hk0⟩ : ∃ k0 : F, k0 = si h * h * s h / (s h * si h - 1) := ⟨_, rfl⟩
      have hk00 : k0 ≠ 0 := by
        rw [hk0]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hm h0) h1) hnu'
      have hsk0 : s k0 ≠ 0 := (map_ne_zero s).2 hk00
      have hk : g * k0 = s (1 - r) * s k0 := by
        have hsnu' : s (s h) * h - 1 ≠ 0 := hsnu
        rw [hg, hk0, hr, hα]; simp only [map_div₀, map_mul, map_sub, map_one, hssi]
        field_simp
      obtain ⟨u, hu⟩ : ∃ u : F, u = a * Z / k0 := ⟨_, rfl⟩
      have hsu : s u = u := by
        rw [hu, map_div₀, map_mul, div_eq_div_iff hsk0 hk00]
        apply mul_left_cancel₀ hsr1
        linear_combination k0 * key + a * Z * hk
      have hcu := hfix u hsu
      have hcZ : c Z = -Z / h ^ 2 := by
        rw [hZ]
        simp only [map_sub, map_mul, hcsi, hcs, hx1, hx2, hcg, hcw]
        rw [hg, hw, hα, hβ]
        simp only [map_sub, map_mul, map_div₀, map_neg, map_one, hssi, hsis]
        field_simp
        ring
      have hck0 : c k0 = 1 / (h * (s h * si h - 1)) := by
        have hnu1 : 1 - s h * si h ≠ 0 := by intro H; apply hnu'; linear_combination -H
        rw [hk0]
        simp only [map_div₀, map_mul, map_sub, map_one, hcs, hcsi, ch, map_neg]
        field_simp
        ring
      have hneg : c u = -u := by
        rw [hu, map_div₀, map_mul, ha, hcZ, hck0, hr, hk0]
        field_simp
      have hu2 : (2:F) * u = 0 := by linear_combination -(hneg.symm.trans hcu)
      have hu0 : u = 0 := (mul_eq_zero.1 hu2).resolve_left two
      rw [hu] at hu0
      rcases div_eq_zero_iff.1 hu0 with H | H
      · exact (mul_eq_zero.1 H).resolve_right hZ0
      · exact absurd H hk00
  have hl'l : l' = l := by rw [hl', ha0]; ring
  have hb0 : b = 0 := by rw [hb, ha0]; ring
  have e1 : (s l - l) * s (x2 * w) = 0 := by
    have := hP1
    rw [hl'l, ha0] at this
    simp only [zero_mul, map_zero, sub_zero, zero_add] at this
    linear_combination this
  have e2 : (l - s l) * (x1 * g) = 0 := by
    have := hsP2
    rw [hb0, map_zero, hl'l, ha0] at this
    linear_combination this
  rw [hγ, ha0, add_zero]
  by_contra hne
  have hne' : s l - l ≠ 0 := sub_ne_zero.2 hne
  have hne'' : l - s l ≠ 0 := by intro H; apply hne'; linear_combination -H
  have hx2z : x2 = 0 := by
    have := (mul_eq_zero.1 e1).resolve_left hne'
    rw [map_eq_zero_iff s (RingHom.injective s)] at this
    exact (mul_eq_zero.1 this).resolve_right hw0
  have hx1z : x1 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hne'')).resolve_right hg0
  apply hx
  rw [hxx, hx1z, hx2z, add_zero]

end ScatPsiCore

open ScatCaps.LinearSets ScatPoly.Construction in
theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hht : h ∉ subfieldOf F p r t) (hh : h ^ (q ^ t + 1) = -1) :
    IsScatteredPoly (subfieldOf F p r 1) (psi q t h) := by
  obtain ⟨fr, hfr⟩ : ∃ fr : ℕ → F →+* F, ∀ k, fr k = iterateFrobenius F p (r * k) :=
    ⟨_, fun _ => rfl⟩
  have fr_apply : ∀ k x, fr k x = x ^ q ^ k := by
    intro k x; rw [hfr, iterateFrobenius_def, hq, pow_mul]
  have fr_comp : ∀ i j x, fr i (fr j x) = fr (i + j) x := by
    intro i j x; rw [fr_apply, fr_apply, fr_apply, ← pow_mul, ← pow_add, add_comm j i]
  have fr_per : ∀ x, fr (2 * t) x = x := by
    intro x; rw [fr_apply, ← hcard]; exact FiniteField.pow_card x
  have fr_zero : ∀ x, fr 0 x = x := by intro x; rw [fr_apply, pow_zero, pow_one]
  obtain ⟨s, hs⟩ : ∃ s : F →+* F, s = fr 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : F →+* F, c = fr t := ⟨_, rfl⟩
  obtain ⟨si, hsi⟩ : ∃ si : F →+* F, si = fr (2 * t - 1) := ⟨_, rfl⟩
  have hssi : ∀ x, s (si x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 1 + (2 * t - 1) = 2 * t by omega, fr_per]
  have hsis : ∀ x, si (s x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 2 * t - 1 + 1 = 2 * t by omega, fr_per]
  have hcc : ∀ x, c (c x) = x := by
    intro x; rw [hc, fr_comp, show t + t = 2 * t by omega, fr_per]
  have hcs : ∀ x, c (s x) = s (c x) := by
    intro x; rw [hc, hs, fr_comp, fr_comp, add_comm]
  have hcsi : ∀ x, c (si x) = si (c x) := by
    intro x; rw [hc, hsi, fr_comp, fr_comp, add_comm]
  have hch : c h * h = -1 := by rw [hc, fr_apply, ← pow_succ]; exact hh
  have h0 : h ≠ 0 := by rintro rfl; simp at hch
  have hnu : s h * si h ≠ 1 := by
    intro H
    apply (proposition_3_2 F p r t q hp hr hq (by omega) hcard h hh).1
    have H' := congrArg s H
    rw [map_mul, hssi, map_one] at H'
    rw [hs, fr_comp, fr_apply] at H'
    rw [pow_succ]; exact H'
  have hfix : ∀ x, s x = x → c x = x := by
    intro x hx
    have : ∀ k, fr k x = x := by
      intro k
      induction k with
      | zero => exact fr_zero x
      | succ k ih => rw [add_comm, ← fr_comp, ih, ← hs, hx]
    rw [hc]; exact this t
  have hpar : ∀ w, s (s w) = w → c w = w ∨ c w = s w := by
    intro w hw
    have h2 : ∀ k, fr (2 * k) w = w := by
      intro k
      induction k with
      | zero => exact fr_zero w
      | succ k ih =>
        rw [show 2 * (k + 1) = 1 + (1 + 2 * k) by ring, ← fr_comp, ← fr_comp, ih, ← hs, hw]
    rcases Nat.even_or_odd' t with ⟨m, hm | hm⟩
    · left; rw [hc, hm]; exact h2 m
    · right; rw [hc, hm, add_comm, ← fr_comp, h2, hs]
  have two : (2 : F) ≠ 0 := by
    intro H2
    have H3 : ((2 : ℕ) : F) = 0 := by exact_mod_cast H2
    rw [CharP.cast_eq_zero_iff F p] at H3
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 H3
    subst this
    exact absurd hp (by decide)
  have hpsi_eq : ∀ v, psi q t h v = s v + c (si v) + h * s h * c (s v) + h / si h * si v := by
    intro v
    have e1 : s v = v ^ q := by rw [hs, fr_apply, pow_one]
    have e2 : c (si v) = v ^ q ^ (t - 1) := by
      rw [hc, hsi, fr_comp, show t + (2 * t - 1) = (t - 1) + 2 * t by omega, ← fr_comp,
        fr_per, fr_apply]
    have e3 : c (s v) = v ^ q ^ (t + 1) := by rw [hc, hs, fr_comp, fr_apply]
    have e4 : si v = v ^ q ^ (2 * t - 1) := by rw [hsi, fr_apply]
    have ch : c h = -1 / h := by field_simp; linear_combination hch
    have e5 : h ^ q ^ (t + 1) = -1 / s h := by
      rw [← fr_apply, ← add_comm 1 t, ← fr_comp, ← hc, ← hs, ch, map_div₀, map_neg, map_one]
    have e6 : h ^ q ^ (2 * t - 1) = si h := by rw [hsi, fr_apply]
    have hs0 : s h ≠ 0 := (map_ne_zero s).2 h0
    unfold psi
    rw [e2, e3, e1, e4, e5, e6]
    field_simp
    ring
  intro z y hz hy hzy
  have hγy : z = z / y * y := by field_simp
  have hΨ : psi q t h (z / y * y) = z / y * psi q t h y := by
    rw [← hγy]
    rw [div_eq_div_iff hz hy] at hzy
    field_simp
    linear_combination hzy
  rw [hpsi_eq, hpsi_eq] at hΨ
  have hsγ := ScatPsiCore.core s c si h hssi hsis hcc hcs hcsi hch hnu hfix hpar two
    (z / y) y hy hΨ
  refine ⟨z / y, ?_, hγy⟩
  rw [subfieldOf, RingHom.mem_eqLocusField, RingHom.id_apply, ← hfr 1, ← hs]
  exact hsγ
