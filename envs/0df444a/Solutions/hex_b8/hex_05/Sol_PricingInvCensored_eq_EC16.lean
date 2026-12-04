-- Prove2me | solution 1 for PricingInvCensored.eq_EC16
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:47:56.531729+00:00
-- url     : https://prove2.me/submissions/200b92f5-d6e5-4df3-bd07-a1f8bdc13c1a

import Mathlib
import Definitions.hex_a4.hex_0b.Def_PricingInvCensored_Model
import Definitions.hex_55.hex_d4.Def_PricingInvCensored_Controller
open Set

open PricingInvCensored

namespace PricingInvCensoredAux

open Set

theorem deriv2_add (f : ℝ → ℝ) (lo hi c : ℝ) (hlt : lo < hi)
    (hf : ContDiffOn ℝ 2 f (Icc lo hi)) :
    ContinuousOn (fun p => f p + c / 2 * p ^ 2) (Icc lo hi) ∧
      DifferentiableOn ℝ (fun p => f p + c / 2 * p ^ 2) (interior (Icc lo hi)) ∧
      DifferentiableOn ℝ (deriv (fun p => f p + c / 2 * p ^ 2)) (interior (Icc lo hi)) ∧
      ∀ x ∈ interior (Icc lo hi), deriv^[2] (fun p => f p + c / 2 * p ^ 2) x =
        iteratedDerivWithin 2 f (Icc lo hi) x + c := by
  rw [interior_Icc]
  have hfd : ∀ y ∈ Ioo lo hi, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
  have hderiv : DifferentiableOn ℝ (deriv f) (Ioo lo hi) :=
    ((hf.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  have heq : EqOn (deriv (fun p => f p + c / 2 * p ^ 2)) (fun y => deriv f y + c * y)
      (Ioo lo hi) := by
    intro y hy
    have h0 : HasDerivAt (fun p => f p + c / 2 * p ^ 2)
        (deriv f y + c / 2 * ((2 : ℕ) * y ^ (2 - 1))) y :=
      (hfd y hy).hasDerivAt.add ((hasDerivAt_pow 2 y).const_mul (c / 2))
    rw [h0.deriv]
    simp
    ring
  have hg : DifferentiableOn ℝ (fun y => deriv f y + c * y) (Ioo lo hi) :=
    hderiv.add ((differentiable_id.const_mul c).differentiableOn)
  refine ⟨hf.continuousOn.add (by fun_prop), ?_, hg.congr heq, ?_⟩
  · intro y hy
    exact ((hfd y hy).add (by fun_prop)).differentiableWithinAt
  · intro x hx
    have hnhds : Ioo lo hi ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
    have h1 : deriv^[2] (fun p => f p + c / 2 * p ^ 2) x =
        deriv (deriv (fun p => f p + c / 2 * p ^ 2)) x := rfl
    have h2 : deriv (deriv (fun p => f p + c / 2 * p ^ 2)) x =
        deriv (fun y => deriv f y + c * y) x :=
      Filter.EventuallyEq.deriv_eq (heq.eventuallyEq_of_mem hnhds)
    have h3 : deriv (fun y => deriv f y + c * y) x = deriv (deriv f) x + c := by
      have h := (((hderiv x hx).differentiableAt hnhds).hasDerivAt.add
        ((hasDerivAt_id x).const_mul c)).deriv
      rw [mul_one] at h
      exact h
    have h4 : iteratedDerivWithin 2 f (Icc lo hi) x = deriv (deriv f) x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
        (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (Ioo_subset_Icc_self hx), iteratedDeriv_eq_iterate]
      rfl
    rw [h1, h2, h3, h4]

theorem conv (f : ℝ → ℝ) (lo hi c : ℝ) (hlt : lo < hi) (hf : ContDiffOn ℝ 2 f (Icc lo hi))
    (h : ∀ p ∈ Icc lo hi, -iteratedDerivWithin 2 f (Icc lo hi) p ≤ c) :
    ConvexOn ℝ (Icc lo hi) (fun p => f p + c / 2 * p ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv2_add f lo hi c hlt hf
  refine convexOn_of_deriv2_nonneg (convex_Icc lo hi) h1 h2 h3 (fun x hx => ?_)
  rw [h4 x hx]
  have := h x (interior_subset hx)
  linarith

theorem conc (f : ℝ → ℝ) (lo hi c : ℝ) (hlt : lo < hi) (hf : ContDiffOn ℝ 2 f (Icc lo hi))
    (h : ∀ p ∈ Icc lo hi, c ≤ -iteratedDerivWithin 2 f (Icc lo hi) p) :
    ConcaveOn ℝ (Icc lo hi) (fun p => f p + c / 2 * p ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv2_add f lo hi c hlt hf
  refine concaveOn_of_deriv2_nonpos (convex_Icc lo hi) h1 h2 h3 (fun x hx => ?_)
  rw [h4 x hx]
  have := h x (interior_subset hx)
  linarith

theorem upper (f : ℝ → ℝ) (lo hi c ps p : ℝ)
    (hconv : ConvexOn ℝ (Icc lo hi) (fun p => f p + c / 2 * p ^ 2)) (hc : 0 ≤ c)
    (hps : ps ∈ Ioo lo hi) (hp : p ∈ Icc lo hi) (hmax : ∀ q ∈ Icc lo hi, f q ≤ f ps) :
    f ps - f p ≤ c * (p - ps) ^ 2 := by
  have hL : 0 < hi - lo := by linarith [hps.1, hps.2]
  have hμ : 0 < min (ps - lo) (hi - ps) := lt_min (by linarith [hps.1]) (by linarith [hps.2])
  set θ := min (ps - lo) (hi - ps) / (hi - lo) with hθ
  have hθ0 : 0 < θ := div_pos hμ hL
  have hθL : θ * (hi - lo) = min (ps - lo) (hi - ps) := by rw [hθ]; field_simp
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hL]
    have := min_le_left (ps - lo) (hi - ps)
    linarith [hps.2]
  have hm1 := min_le_left (ps - lo) (hi - ps)
  have hm2 := min_le_right (ps - lo) (hi - ps)
  have hup : θ * (p - ps) ≤ min (ps - lo) (hi - ps) := by
    rw [← hθL]; exact mul_le_mul_of_nonneg_left (by linarith [hp.2, hps.1]) hθ0.le
  have hdn : -(min (ps - lo) (hi - ps)) ≤ θ * (p - ps) := by
    rw [← hθL]
    have := mul_le_mul_of_nonneg_left (by linarith [hp.1, hps.2] : ps - p ≤ hi - lo) hθ0.le
    linarith
  set q := ps - θ * (p - ps) with hq
  have hqm : q ∈ Icc lo hi := ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩
  have h1θ : 0 < 1 + θ := by linarith
  have hcomb : (θ / (1 + θ)) • p + (1 / (1 + θ)) • q = ps := by
    rw [hq]; simp only [smul_eq_mul]; field_simp; ring
  have ha : (0 : ℝ) ≤ θ / (1 + θ) := div_nonneg hθ0.le h1θ.le
  have hb : (0 : ℝ) ≤ 1 / (1 + θ) := div_nonneg zero_le_one h1θ.le
  have hab : θ / (1 + θ) + 1 / (1 + θ) = 1 := by
    rw [← add_div, add_comm, div_self h1θ.ne']
  have hcv := hconv.2 hp hqm ha hb hab
  rw [hcomb] at hcv
  have hcv' : f ps + c / 2 * ps ^ 2 ≤
      θ / (1 + θ) * (f p + c / 2 * p ^ 2) + 1 / (1 + θ) * (f q + c / 2 * q ^ 2) := hcv
  have hsc : (1 + θ) * (f ps + c / 2 * ps ^ 2) ≤
      θ * (f p + c / 2 * p ^ 2) + (f q + c / 2 * q ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hcv' h1θ.le
    have e : (1 + θ) * (θ / (1 + θ) * (f p + c / 2 * p ^ 2) +
        1 / (1 + θ) * (f q + c / 2 * q ^ 2)) =
        θ * (f p + c / 2 * p ^ 2) + (f q + c / 2 * q ^ 2) := by field_simp
    rwa [e] at h
  have hfq := hmax q hqm
  have hid : θ * p ^ 2 + q ^ 2 - (1 + θ) * ps ^ 2 = θ * (1 + θ) * (p - ps) ^ 2 := by
    rw [hq]; ring
  have hmain : θ * (f ps - f p) ≤ θ * (c * (p - ps) ^ 2) := by
    have h5 : θ * (f ps - f p) ≤ c / 2 * (θ * (1 + θ) * (p - ps) ^ 2) := by
      rw [← hid]; nlinarith
    have h6 : c / 2 * (θ * (1 + θ) * (p - ps) ^ 2) ≤ θ * (c * (p - ps) ^ 2) := by
      have : 0 ≤ c * (p - ps) ^ 2 * θ := by positivity
      nlinarith
    linarith
  exact le_of_mul_le_mul_left hmain hθ0

theorem lower_right (f : ℝ → ℝ) (lo hi c ps α β : ℝ)
    (hconc : ConcaveOn ℝ (Icc lo hi) (fun p => f p + c / 2 * p ^ 2)) (hc : 0 ≤ c)
    (hps : lo ≤ ps) (h1 : ps < α) (h2 : α < β) (h3 : β ≤ hi) (hmax : f α ≤ f ps) :
    f β - f α ≤ -(c / 2) * (β - α) ^ 2 := by
  have hd : 0 < β - ps := by linarith
  have hcomb : ((β - α) / (β - ps)) • ps + ((α - ps) / (β - ps)) • β = α := by
    simp only [smul_eq_mul]; field_simp; ring
  have hcv := hconc.2 (show ps ∈ Icc lo hi from ⟨hps, by linarith⟩)
    (show β ∈ Icc lo hi from ⟨by linarith, h3⟩)
    (show (0 : ℝ) ≤ (β - α) / (β - ps) from div_nonneg (by linarith) hd.le)
    (show (0 : ℝ) ≤ (α - ps) / (β - ps) from div_nonneg (by linarith) hd.le)
    (show (β - α) / (β - ps) + (α - ps) / (β - ps) = 1 by
      rw [← add_div, show β - α + (α - ps) = β - ps by ring, div_self hd.ne'])
  rw [hcomb] at hcv
  have hcv' : (β - α) / (β - ps) * (f ps + c / 2 * ps ^ 2) +
      (α - ps) / (β - ps) * (f β + c / 2 * β ^ 2) ≤ f α + c / 2 * α ^ 2 := hcv
  have hsc : (β - α) * (f ps + c / 2 * ps ^ 2) + (α - ps) * (f β + c / 2 * β ^ 2) ≤
      (β - ps) * (f α + c / 2 * α ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hcv' hd.le
    have e : (β - ps) * ((β - α) / (β - ps) * (f ps + c / 2 * ps ^ 2) +
        (α - ps) / (β - ps) * (f β + c / 2 * β ^ 2)) =
        (β - α) * (f ps + c / 2 * ps ^ 2) + (α - ps) * (f β + c / 2 * β ^ 2) := by field_simp
    rwa [e] at h
  have hid : (β - α) * ps ^ 2 + (α - ps) * β ^ 2 - (β - ps) * α ^ 2 =
      (β - α) * (α - ps) * (β - ps) := by ring
  have hx : 0 < α - ps := by linarith
  have hmain : (α - ps) * (c / 2 * (β - α) ^ 2) ≤ (α - ps) * (f α - f β) := by
    have h5 : c / 2 * ((β - α) * (α - ps) * (β - ps)) ≤ (α - ps) * (f α - f β) := by
      rw [← hid]
      have := mul_le_mul_of_nonneg_left hmax (by linarith : 0 ≤ β - α)
      nlinarith
    have h6 : (α - ps) * (c / 2 * (β - α) ^ 2) ≤ c / 2 * ((β - α) * (α - ps) * (β - ps)) := by
      have : 0 ≤ c / 2 * (β - α) * (α - ps) * (α - ps) := by positivity
      nlinarith
    linarith
  have := le_of_mul_le_mul_left hmain hx
  linarith

theorem lower_left (f : ℝ → ℝ) (lo hi c ps α β : ℝ)
    (hconc : ConcaveOn ℝ (Icc lo hi) (fun p => f p + c / 2 * p ^ 2)) (hc : 0 ≤ c)
    (hα : lo ≤ α) (h1 : α < β) (h2 : β < ps) (h3 : ps ≤ hi) (hmax : f β ≤ f ps) :
    c / 2 * (β - α) ^ 2 ≤ f β - f α := by
  have hd : 0 < ps - α := by linarith
  have hcomb : ((β - α) / (ps - α)) • ps + ((ps - β) / (ps - α)) • α = β := by
    simp only [smul_eq_mul]; field_simp; ring
  have hcv := hconc.2 (show ps ∈ Icc lo hi from ⟨by linarith, h3⟩)
    (show α ∈ Icc lo hi from ⟨hα, by linarith⟩)
    (show (0 : ℝ) ≤ (β - α) / (ps - α) from div_nonneg (by linarith) hd.le)
    (show (0 : ℝ) ≤ (ps - β) / (ps - α) from div_nonneg (by linarith) hd.le)
    (show (β - α) / (ps - α) + (ps - β) / (ps - α) = 1 by
      rw [← add_div, show β - α + (ps - β) = ps - α by ring, div_self hd.ne'])
  rw [hcomb] at hcv
  have hcv' : (β - α) / (ps - α) * (f ps + c / 2 * ps ^ 2) +
      (ps - β) / (ps - α) * (f α + c / 2 * α ^ 2) ≤ f β + c / 2 * β ^ 2 := hcv
  have hsc : (β - α) * (f ps + c / 2 * ps ^ 2) + (ps - β) * (f α + c / 2 * α ^ 2) ≤
      (ps - α) * (f β + c / 2 * β ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hcv' hd.le
    have e : (ps - α) * ((β - α) / (ps - α) * (f ps + c / 2 * ps ^ 2) +
        (ps - β) / (ps - α) * (f α + c / 2 * α ^ 2)) =
        (β - α) * (f ps + c / 2 * ps ^ 2) + (ps - β) * (f α + c / 2 * α ^ 2) := by field_simp
    rwa [e] at h
  have hid : (β - α) * ps ^ 2 + (ps - β) * α ^ 2 - (ps - α) * β ^ 2 =
      (β - α) * (ps - β) * (ps - α) := by ring
  have hx : 0 < ps - β := by linarith
  have hmain : (ps - β) * (c / 2 * (β - α) ^ 2) ≤ (ps - β) * (f β - f α) := by
    have h5 : c / 2 * ((β - α) * (ps - β) * (ps - α)) ≤ (ps - β) * (f β - f α) := by
      rw [← hid]
      have := mul_le_mul_of_nonneg_left hmax (by linarith : 0 ≤ β - α)
      nlinarith
    have h6 : (ps - β) * (c / 2 * (β - α) ^ 2) ≤ c / 2 * ((β - α) * (ps - β) * (ps - α)) := by
      have : 0 ≤ c / 2 * (β - α) * (ps - β) * (ps - β) := by positivity
      nlinarith
    linarith
  exact le_of_mul_le_mul_left hmain hx

theorem G_max (I : PricingInvCensored.Instance) (pStar yStar : ℝ)
    (hA1 : PricingInvCensored.Assumption1 I pStar yStar) :
    ∀ q ∈ Icc I.market.low I.market.high, PricingInvCensored.G I q ≤ PricingInvCensored.G I pStar := by
  intro q hq
  have hbd : BddAbove (Set.range fun y : ℝ => I.market.Q pStar y) :=
    ⟨I.market.Q pStar yStar, by
      rintro _ ⟨y, rfl⟩
      exact hA1.clairvoyant_max pStar (Ioo_subset_Icc_self hA1.pStar_mem) y⟩
  have h1 : PricingInvCensored.G I q ≤ I.market.Q pStar yStar :=
    ciSup_le fun y => hA1.clairvoyant_max q hq y
  have h2 : I.market.Q pStar yStar ≤ PricingInvCensored.G I pStar := le_ciSup hbd yStar
  exact le_trans h1 h2

end PricingInvCensoredAux

namespace PricingInvCensoredAux

theorem case13 (I : Instance) (pStar yStar : ℝ) (hA1 : Assumption1 I pStar yStar)
    (hA2 : Assumption2 I) (α β : ℝ) (hα : I.market.low ≤ α) (hαβ : α < β)
    (hβ : β ≤ I.market.high) :
    (pStar < α → G I β - G I α ≤ -(I.s ^ 2 / 2) * (β - α) ^ 2) ∧
      (β < pStar → I.s ^ 2 / 2 * (β - α) ^ 2 ≤ G I β - G I α) := by
  have hconc := conc (G I) I.market.low I.market.high (I.s ^ 2) hA1.low_lt_high hA2.G_contDiffOn
    (fun q hq => (hA2.curvature q hq).1)
  have hmax := G_max I pStar yStar hA1
  constructor
  · intro h
    exact lower_right (G I) I.market.low I.market.high (I.s ^ 2) pStar α β hconc (sq_nonneg _)
      hA1.pStar_mem.1.le h hαβ hβ (hmax α ⟨hα, by linarith⟩)
  · intro h
    exact lower_left (G I) I.market.low I.market.high (I.s ^ 2) pStar α β hconc (sq_nonneg _)
      hα hαβ h hA1.pStar_mem.2.le (hmax β ⟨by linarith, hβ⟩)

end PricingInvCensoredAux

theorem solution (I : Instance) (pStar yStar : ℝ) (hA1 : Assumption1 I pStar yStar)
    (hA2 : Assumption2 I) (D L U : ℕ → ℝ) (Z : ℕ) (hL0 : L 0 = I.market.low)
    (hU0 : U 0 = I.market.high)
    (hstep : ∀ ζ : ℕ, (L (ζ + 1), U (ζ + 1)) = trisect (L ζ) (U ζ) (D ζ))
    (hacc : ∀ ζ < Z, |D ζ - (G I (trisectBeta (L ζ) (U ζ)) - G I (trisectAlpha (L ζ) (U ζ)))| ≤
      I.s ^ 2 / 4 * (trisectBeta (L ζ) (U ζ) - trisectAlpha (L ζ) (U ζ)) ^ 2) :
    ∀ ζ ≤ Z, pStar ∈ Icc (L ζ) (U ζ) := by
  have inv : ∀ ζ, ζ ≤ Z → pStar ∈ Icc (L ζ) (U ζ) ∧ I.market.low ≤ L ζ ∧
      U ζ ≤ I.market.high ∧ L ζ < U ζ := by
    intro ζ
    induction ζ with
    | zero =>
      intro _
      rw [hL0, hU0]
      exact ⟨Ioo_subset_Icc_self hA1.pStar_mem, le_refl _, le_refl _, hA1.low_lt_high⟩
    | succ ζ ih =>
      intro hζ
      obtain ⟨hmem, hlo, hhi, hlt⟩ := ih (Nat.le_of_succ_le hζ)
      have hαβ : trisectAlpha (L ζ) (U ζ) < trisectBeta (L ζ) (U ζ) := by
        unfold trisectAlpha trisectBeta; linarith
      have hαlo : I.market.low ≤ trisectAlpha (L ζ) (U ζ) := by
        unfold trisectAlpha; linarith
      have hβhi : trisectBeta (L ζ) (U ζ) ≤ I.market.high := by
        unfold trisectBeta; linarith
      have hc := PricingInvCensoredAux.case13 I pStar yStar hA1 hA2 _ _ hαlo hαβ hβhi
      have ha := abs_le.mp (hacc ζ (Nat.lt_of_succ_le hζ))
      have hs : 0 < I.s ^ 2 / 4 * (trisectBeta (L ζ) (U ζ) - trisectAlpha (L ζ) (U ζ)) ^ 2 := by
        have h1 := hA2.s_pos
        have h2 : 0 < trisectBeta (L ζ) (U ζ) - trisectAlpha (L ζ) (U ζ) := by linarith
        positivity
      have hst := hstep ζ
      unfold trisect at hst
      by_cases hD : 0 < D ζ
      · rw [if_pos hD] at hst
        have e1 : L (ζ + 1) = trisectAlpha (L ζ) (U ζ) := congrArg Prod.fst hst
        have e2 : U (ζ + 1) = U ζ := congrArg Prod.snd hst
        rw [e1, e2]
        refine ⟨⟨?_, hmem.2⟩, hαlo, hhi, ?_⟩
        · by_contra hcon
          push Not at hcon
          have := hc.1 hcon
          nlinarith [ha.1, ha.2]
        · unfold trisectAlpha; linarith
      · rw [if_neg hD] at hst
        have e1 : L (ζ + 1) = L ζ := congrArg Prod.fst hst
        have e2 : U (ζ + 1) = trisectBeta (L ζ) (U ζ) := congrArg Prod.snd hst
        rw [e1, e2]
        refine ⟨⟨hmem.1, ?_⟩, hlo, hβhi, ?_⟩
        · by_contra hcon
          push Not at hcon
          have := hc.2 hcon
          nlinarith [ha.1, ha.2]
        · unfold trisectBeta; linarith
  exact fun ζ hζ => (inv ζ hζ).1
