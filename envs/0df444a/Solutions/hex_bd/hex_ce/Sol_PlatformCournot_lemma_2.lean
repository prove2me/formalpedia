-- Prove2me | solution 1 for PlatformCournot.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:06:56.162401+00:00
-- url     : https://prove2.me/submissions/df50a8cb-0073-4a23-a56d-87c3522f477e

import Mathlib
import Definitions.hex_94.hex_77.Def_PlatformCournot_Assumption1
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_13.hex_ff.Def_PlatformCournot_poa
import Definitions.hex_c9.hex_95.Def_PlatformCournot_rightDerivLinearization
import Theorems.hex_a6.hex_f6.Thm_PlatformCournot_lemma_1

open PlatformCournot
open scoped ENNReal

private lemma integral_price_l2 {m : ℕ} (D : AffineDemand m) (j : Fin m) (d : ℝ) :
    ∫ z in (0 : ℝ)..d, D.price j z = D.α j * d - D.β j * d ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun z => D.α j * z - D.β j * z ^ 2 / 2) (D.price j x) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => D.α j * z) (D.α j * 1) x :=
      (hasDerivAt_id x).const_mul (D.α j)
    have h2 : HasDerivAt (fun z : ℝ => D.β j * z ^ 2 / 2) (D.β j * (2 * x ^ 1) / 2) x :=
      (((hasDerivAt_pow 2 x).const_mul (D.β j)).div_const 2)
    have hsub := h1.sub h2
    have heq : D.α j * 1 - D.β j * (2 * x ^ 1) / 2 = D.price j x := by
      unfold AffineDemand.price; ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun z => D.price j z) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold AffineDemand.price
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma convex_secant_ineq {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    (x₃ - x₁) * f x₂ ≤ (x₃ - x₂) * f x₁ + (x₂ - x₁) * f x₃ := by
  have h13 : 0 < x₃ - x₁ := by linarith
  have ha : 0 ≤ (x₃ - x₂) / (x₃ - x₁) := div_nonneg (by linarith) (le_of_lt h13)
  have hb : 0 ≤ (x₂ - x₁) / (x₃ - x₁) := div_nonneg (by linarith) (le_of_lt h13)
  have hab : (x₃ - x₂) / (x₃ - x₁) + (x₂ - x₁) / (x₃ - x₁) = 1 := by field_simp; ring
  have hcomb : (x₃ - x₂) / (x₃ - x₁) * x₁ + (x₂ - x₁) / (x₃ - x₁) * x₃ = x₂ := by
    field_simp; ring
  have hc := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₃) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt h13)
  have hsimp : (x₃ - x₁) * ((x₃ - x₂) / (x₃ - x₁) * f x₁ + (x₂ - x₁) / (x₃ - x₁) * f x₃) =
      (x₃ - x₂) * f x₁ + (x₂ - x₁) * f x₃ := by field_simp
  linarith

private lemma convex_slope_le_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s x₁ x₂ : ℝ} (h1 : s < x₁) (h12 : x₁ < x₂) :
    (f x₁ - f s) / (x₁ - s) ≤ (f x₂ - f s) / (x₂ - s) := by
  have hineq := convex_secant_ineq hf h1 h12
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma convex_slope_cross {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {y s x : ℝ} (hys : y < s) (hsx : s < x) :
    (f s - f y) / (s - y) ≤ (f x - f s) / (x - s) := by
  have hineq := convex_secant_ineq hf hys hsx
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma convex_hasDerivWithinAt_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (s : ℝ) :
    let L := derivWithin f (Set.Ici s) s
    HasDerivWithinAt f L (Set.Ici s) s ∧
      ∀ x : ℝ, f s + L * (x - s) ≤ f x := by
  let g : ℝ → ℝ := fun x => (f x - f s) / (x - s)
  have hbdd : BddBelow (g '' Set.Ioi s) := by
    refine ⟨(f s - f (s - 1)) / (s - (s - 1)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact convex_slope_cross hf (by linarith) hx
  have hne : (g '' Set.Ioi s).Nonempty := ⟨g (s + 1), s + 1, by simp, rfl⟩
  let L0 : ℝ := sInf (g '' Set.Ioi s)
  have htend : Filter.Tendsto g (nhdsWithin s (Set.Ioi s)) (nhds L0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀lt⟩ := exists_lt_of_csInf_lt hne (by linarith : L0 < L0 + ε)
    refine ⟨x₀ - s, by linarith [Set.mem_Ioi.mp hx₀], fun x hx hdist => ?_⟩
    have hsx : s < x := Set.mem_Ioi.mp hx
    have hxlt : x < x₀ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist
      linarith
    have hge : L0 ≤ g x := csInf_le hbdd ⟨x, hx, rfl⟩
    have hle : g x ≤ g x₀ := convex_slope_le_left hf hsx hxlt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hderiv : HasDerivWithinAt f L0 (Set.Ici s) s := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici s \ {s} = Set.Ioi s := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hdiff]
    have hslope_eq : slope f s = g := by
      funext x
      simp only [slope_def_field, g]
    rw [hslope_eq]
    exact htend
  have hLeq : derivWithin f (Set.Ici s) s = L0 :=
    hderiv.derivWithin (uniqueDiffWithinAt_Ici s)
  dsimp only
  rw [hLeq]
  refine ⟨hderiv, fun x => ?_⟩
  rcases lt_trichotomy x s with hlt | rfl | hgt
  · have hle : (f s - f x) / (s - x) ≤ L0 := by
      apply le_csInf hne
      rintro _ ⟨y, hy, rfl⟩
      exact convex_slope_cross hf hlt hy
    have hpos : 0 < s - x := by linarith
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith
  · linarith
  · have hge : L0 ≤ (f x - f s) / (x - s) := csInf_le hbdd ⟨x, hgt, rfl⟩
    have hpos : 0 < x - s := by linarith
    have hmul := (le_div_iff₀ hpos).mp hge
    linarith

private lemma assumption1_rightDeriv_nonneg {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf0 : ∀ x ≤ 0, f x = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ derivWithin f (Set.Ici s) s := by
  have ⟨_, hsub⟩ := convex_hasDerivWithinAt_right hf_conv s
  by_contra hlt
  push Not at hlt
  set L := derivWithin f (Set.Ici s) s
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h1 := hsub (-1)
    have hf_neg : f (-1) = 0 := hf0 (-1) (by norm_num)
    have hf_zero : f 0 = 0 := hf0 0 (le_refl 0)
    linarith
  · have h1 := hsub (0)
    have h2 : f 0 = 0 := hf0 0 (le_refl 0)
    have h3 : 0 ≤ f s := hf_nonneg s
    have hneg : f s + L * (0 - s) ≤ f 0 := h1
    -- wait: if L < 0 and s > 0, L * (-s) > 0, so f s + (-L)*s > 0 = f 0!
    nlinarith

private lemma assumption1_linearCost {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Assumption1 (fun i => linearCost (c i)) := by
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linearCost
    have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => c i * x) :=
      (LinearMap.mulLeft ℝ (c i)).convexOn convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun _ : ℝ => (0 : ℝ)) := convexOn_const 0 convex_univ
    exact h1.sup h2
  · intro x hx
    have heq : ∀ᶠ y in nhds x, linearCost (c i) y = c i * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold linearCost
      exact max_eq_left (mul_nonneg (hc i) (le_of_lt hy))
    have hdiff : DifferentiableAt ℝ (linearCost (c i)) x :=
      ((differentiableAt_id.const_mul (c i)).congr_of_eventuallyEq heq)
    exact hdiff.differentiableWithinAt
  · intro x hx
    unfold linearCost
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hc i) hx)
  · intro x
    unfold linearCost
    exact le_max_right _ _

private lemma demand_update_single {n m : ℕ} (q : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m)
    (y : ℝ) (k : Fin m) :
    demand (Function.update q i (Function.update (q i) j y)) k =
      if k = j then demand q j + (y - q i j) else demand q k := by
  unfold demand
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun l => q l k) (Finset.mem_univ i)]
  have hrest :
      ∑ l ∈ Finset.univ.erase i, Function.update q i (Function.update (q i) j y) l k =
        ∑ l ∈ Finset.univ.erase i, q l k := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, Function.update_self]
    rw [← Finset.add_sum_erase Finset.univ (fun l => q l k) (Finset.mem_univ i)]
    ring
  · simp only [hkj, ↓reduceIte, Function.update_of_ne hkj]

private lemma supply_update_single {n m : ℕ} (q : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m)
    (y : ℝ) :
    supply (Function.update q i (Function.update (q i) j y)) i = supply q i + (y - q i j) := by
  unfold supply
  simp only [Function.update_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun k => q i k) (Finset.mem_univ j)]
  have hrest :
      ∑ k ∈ Finset.univ.erase j, Function.update (q i) j y k =
        ∑ k ∈ Finset.univ.erase j, q i k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  ring

private lemma payoff_update_single_sub {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (q : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) (y : ℝ) :
    payoff D C (Function.update q i (Function.update (q i) j y)) i - payoff D C q i =
      (y - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j) - D.β j * (y - q i j) ^ 2 -
        (C i (supply q i + (y - q i j)) - C i (supply q i)) := by
  unfold payoff
  rw [supply_update_single]
  have hrev :
      (∑ k, Function.update q i (Function.update (q i) j y) i k *
          D.price k (demand (Function.update q i (Function.update (q i) j y)) k)) -
        (∑ k, q i k * D.price k (demand q k)) =
      (y - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j) - D.β j * (y - q i j) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest :
        ∑ k ∈ Finset.univ.erase j,
          (Function.update q i (Function.update (q i) j y) i k *
              D.price k (demand (Function.update q i (Function.update (q i) j y)) k) -
            q i k * D.price k (demand q k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hne := Finset.ne_of_mem_erase hk
      rw [Function.update_self, Function.update_of_ne hne, demand_update_single, if_neg hne]
      ring
    rw [hrest, add_zero, Function.update_self, Function.update_self, demand_update_single,
        if_pos rfl]
    unfold AffineDemand.price
    ring
  linarith

private lemma nash_stationarity {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (q : Fin n → Fin m → ℝ) (hq : IsNash D C Set.univ q)
    (i : Fin n) (j : Fin m) :
    let lam := derivWithin (C i) (Set.Ici (supply q i)) (supply q i)
    D.α j - D.β j * demand q j - D.β j * q i j ≤ lam ∧
      (0 < q i j → D.α j - D.β j * demand q j - D.β j * q i j = lam) := by
  set s := supply q i
  set lam := derivWithin (C i) (Set.Ici s) s
  have ⟨hderiv_right, _⟩ := convex_hasDerivWithinAt_right (hC i).1 s
  have hle : D.α j - D.β j * demand q j - D.β j * q i j ≤ lam := by
    have hslope_tend :
        Filter.Tendsto (fun h : ℝ => (C i (s + h) - C i s) / h) (nhdsWithin 0 (Set.Ioi 0))
          (nhds lam) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_right
      have hdiff : Set.Ici s \ {s} = Set.Ioi s := by
        ext x; simp [lt_iff_le_and_ne, ne_comm]
      rw [hdiff] at h1
      have hcomp : Filter.Tendsto (fun h : ℝ => s + h) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin s (Set.Ioi s)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Filter.Tendsto (fun h : ℝ => s + h) (nhds 0) (nhds (s + 0)) :=
            tendsto_const_nhds.add Filter.tendsto_id
          rw [add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          simp only [Set.mem_Ioi] at hh ⊢
          linarith
      have h2 := h1.comp hcomp
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    have hconst_tend :
        Filter.Tendsto (fun h : ℝ => D.α j - D.β j * demand q j - D.β j * q i j - D.β j * h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (D.α j - D.β j * demand q j - D.β j * q i j)) := by
      have : Filter.Tendsto (fun h : ℝ => D.α j - D.β j * demand q j - D.β j * q i j - D.β j * h)
          (nhds 0) (nhds (D.α j - D.β j * demand q j - D.β j * q i j - D.β j * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul Filter.tendsto_id)
      rw [mul_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        D.α j - D.β j * demand q j - D.β j * q i j - D.β j * h ≤ (C i (s + h) - C i s) / h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh_pos : 0 < h := Set.mem_Ioi.mp hh
      have hx : Function.update (q i) j (q i j + h) ∈ feasibleSupply Set.univ i := by
        intro k
        refine ⟨?_, fun hc => False.elim (hc (Set.mem_univ _))⟩
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; linarith [(hq.1 i k).1]
        · rw [Function.update_of_ne hkj]; exact (hq.1 i k).1
      have hpay := hq.2 i _ hx
      have hsub := payoff_update_single_sub D C q i j (q i j + h)
      have hdiff : q i j + h - q i j = h := by ring
      rw [hdiff] at hsub
      have hineq : h * (D.α j - D.β j * demand q j - D.β j * q i j) - D.β j * h ^ 2 ≤
          C i (s + h) - C i s := by linarith
      rw [le_div_iff₀ hh_pos]
      nlinarith
    exact le_of_tendsto_of_tendsto hconst_tend hslope_tend hev
  refine ⟨hle, fun hpos => le_antisymm hle ?_⟩
  have hs_pos : 0 < s := by
    have hge : q i j ≤ s :=
      Finset.single_le_sum (fun k _ => (hq.1 i k).1) (Finset.mem_univ j)
    linarith
  have hdiffAt : DifferentiableAt ℝ (C i) s :=
    (hC i).2.1.differentiableAt (Ioi_mem_nhds hs_pos)
  have hhasDeriv : HasDerivAt (C i) lam s := by
    have h1 := hdiffAt.hasDerivAt
    have h2 : deriv (C i) s = lam := by
      have h1w := h1.hasDerivWithinAt (s := Set.Ici s)
      exact (h1w.derivWithin (uniqueDiffWithinAt_Ici s)).symm
    rwa [h2] at h1
  have hslope_left :
      Filter.Tendsto (fun h : ℝ => (C i s - C i (s - h)) / h) (nhdsWithin 0 (Set.Ioi 0))
        (nhds lam) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hhasDeriv
    have hcomp : Filter.Tendsto (fun h : ℝ => s - h) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin s {s}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Filter.Tendsto (fun h : ℝ => s - h) (nhds 0) (nhds (s - 0)) :=
          tendsto_const_nhds.sub Filter.tendsto_id
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [Set.mem_Ioi.mp hh]
    have h2 := h1.comp hcomp
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_ne : h ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hh)
    simp only [Function.comp_apply, slope_def_field]
    have hsub_eq : s - h - s = -h := by ring
    rw [hsub_eq]
    field_simp
    ring
  have hconst_tend :
      Filter.Tendsto (fun h : ℝ => D.α j - D.β j * demand q j - D.β j * q i j + D.β j * h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (D.α j - D.β j * demand q j - D.β j * q i j)) := by
    have : Filter.Tendsto (fun h : ℝ => D.α j - D.β j * demand q j - D.β j * q i j + D.β j * h)
        (nhds 0) (nhds (D.α j - D.β j * demand q j - D.β j * q i j + D.β j * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul Filter.tendsto_id)
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (C i s - C i (s - h)) / h ≤ D.α j - D.β j * demand q j - D.β j * q i j + D.β j * h := by
    have hmem : Set.Ioo (0 : ℝ) (q i j) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hpos
    filter_upwards [hmem] with h ⟨hh_pos, hh_lt⟩
    have hx : Function.update (q i) j (q i j - h) ∈ feasibleSupply Set.univ i := by
      intro k
      refine ⟨?_, fun hc => False.elim (hc (Set.mem_univ _))⟩
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]; linarith
      · rw [Function.update_of_ne hkj]; exact (hq.1 i k).1
    have hpay := hq.2 i _ hx
    have hsub := payoff_update_single_sub D C q i j (q i j - h)
    have hdiff : q i j - h - q i j = -h := by ring
    rw [hdiff] at hsub
    have harg : s + -h = s - h := by ring
    rw [harg] at hsub
    have hineq : C i s - C i (s - h) ≤
        h * (D.α j - D.β j * demand q j - D.β j * q i j) + D.β j * h ^ 2 := by linarith
    rw [div_le_iff₀ hh_pos]
    nlinarith
  exact le_of_tendsto_of_tendsto hslope_left hconst_tend hev

private lemma isNash_rightDerivLinearization {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (q : Fin n → Fin m → ℝ) (hq : IsNash D C Set.univ q) :
    IsNash D (rightDerivLinearization C q) Set.univ q := by
  refine ⟨hq.1, fun i x hx => ?_⟩
  set lam := derivWithin (C i) (Set.Ici (supply q i)) (supply q i)
  have hsi : 0 ≤ supply q i := Finset.sum_nonneg (fun j _ => (hq.1 i j).1)
  have hlam : 0 ≤ lam :=
    assumption1_rightDeriv_nonneg (hC i).1 (hC i).2.2.1 (hC i).2.2.2 hsi
  have hxi : 0 ≤ supply (Function.update q i x) i := by
    unfold supply
    simp only [Function.update_self]
    exact Finset.sum_nonneg (fun j _ => (hx j).1)
  have hc1 : rightDerivLinearization C q i (supply (Function.update q i x) i) =
      lam * (∑ j, x j) := by
    unfold rightDerivLinearization linearCost supply
    simp only [Function.update_self]
    exact max_eq_left (mul_nonneg hlam (Finset.sum_nonneg (fun j _ => (hx j).1)))
  have hc2 : rightDerivLinearization C q i (supply q i) = lam * (∑ j, q i j) := by
    unfold rightDerivLinearization linearCost
    rw [max_eq_left (mul_nonneg hlam hsi)]
    rfl
  unfold payoff
  dsimp only
  rw [hc1, hc2]
  have hdiff :
      ((∑ j, Function.update q i x i j * D.price j (demand (Function.update q i x) j)) -
          lam * ∑ j, x j) -
        ((∑ j, q i j * D.price j (demand q j)) - lam * ∑ j, q i j) =
      ∑ j, ((x j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j - lam) -
        D.β j * (x j - q i j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ j, Function.update q i x i j * D.price j (demand (Function.update q i x) j)) -
        (∑ j, lam * x j) =
        ∑ j, (x j * D.price j (demand (Function.update q i x) j) - lam * x j) := by
      rw [← Finset.sum_sub_distrib]
      simp only [Function.update_self]
    have h2 : (∑ j, q i j * D.price j (demand q j)) - (∑ j, lam * q i j) =
        ∑ j, (q i j * D.price j (demand q j) - lam * q i j) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hd : demand (Function.update q i x) j = demand q j + (x j - q i j) := by
      unfold demand
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k => q k j) (Finset.mem_univ i)]
      have hrest :
          ∑ k ∈ Finset.univ.erase i, Function.update q i x k j =
            ∑ k ∈ Finset.univ.erase i, q k j := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest, Function.update_self]
      ring
    rw [hd]
    unfold AffineDemand.price
    ring
  have hnonpos :
      ∑ j, ((x j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j - lam) -
        D.β j * (x j - q i j) ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    have ⟨hle, heq⟩ := nash_stationarity D C hC q hq i j
    have hterm1 : (x j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j - lam) ≤ 0 := by
      rcases eq_or_lt_of_le (hq.1 i j).1 with hzero | hpos
      · rw [← hzero] at hle ⊢
        rw [sub_zero]
        have hle' : D.α j - D.β j * demand q j - D.β j * 0 ≤ lam := hle
        exact mul_nonpos_of_nonneg_of_nonpos (hx j).1 (by linarith)
      · rw [heq hpos, sub_self, mul_zero]
    have hterm2 : 0 ≤ D.β j * (x j - q i j) ^ 2 :=
      mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)
    linarith
  linarith

private lemma socialWelfare_nonneg_of_isNash {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC0 : ∀ i, C i 0 = 0) (q : Fin n → Fin m → ℝ) (hq : IsNash D C Set.univ q) :
    0 ≤ socialWelfare D C q := by
  have hpay_nonneg : ∀ i, 0 ≤ payoff D C q i := by
    intro i
    have h0 : (0 : Fin m → ℝ) ∈ feasibleSupply Set.univ i := fun j => ⟨le_refl 0, fun _ => rfl⟩
    have hle := hq.2 i 0 h0
    have hpay0 : payoff D C (Function.update q i 0) i = 0 := by
      unfold payoff supply
      simp only [Function.update_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, hC0 i,
        sub_self]
    linarith
  have hid : socialWelfare D C q =
      (∑ i, payoff D C q i) + ∑ j, D.β j * demand q j ^ 2 / 2 := by
    unfold socialWelfare payoff
    simp_rw [integral_price_l2]
    have hpay_sum :
        ∑ i, ((∑ j, q i j * D.price j (demand q j)) - C i (supply q i)) =
          (∑ j, ∑ i, q i j * D.price j (demand q j)) - ∑ i, C i (supply q i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have hrev :
        ∑ j, ∑ i, q i j * D.price j (demand q j) =
          ∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      unfold demand AffineDemand.price
      ring
    have hcomb :
        (∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2)) +
          (∑ j, D.β j * demand q j ^ 2 / 2) =
        ∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  rw [hid]
  exact add_nonneg (Finset.sum_nonneg (fun i _ => hpay_nonneg i))
    (Finset.sum_nonneg (fun j _ => div_nonneg (mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _))
      (by norm_num)))

private lemma socialWelfare_bddAbove {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC_nonneg : ∀ i x, 0 ≤ C i x) (E : Set (Fin n × Fin m)) :
    BddAbove (socialWelfare D C '' feasibleProfiles E) := by
  refine ⟨∑ j, D.α j ^ 2 / (2 * D.β j), ?_⟩
  rintro _ ⟨q, _, rfl⟩
  unfold socialWelfare
  simp_rw [integral_price_l2]
  have hcost : 0 ≤ ∑ i, C i (supply q i) := Finset.sum_nonneg (fun i _ => hC_nonneg i _)
  have hquad : ∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2) ≤
      ∑ j, D.α j ^ 2 / (2 * D.β j) := by
    apply Finset.sum_le_sum
    intro j _
    have hb : 0 < D.β j := D.β_pos j
    have hsq : 0 ≤ D.β j / 2 * (demand q j - D.α j / D.β j) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hid : D.α j ^ 2 / (2 * D.β j) - (D.α j * demand q j - D.β j * demand q j ^ 2 / 2) =
        D.β j / 2 * (demand q j - D.α j / D.β j) ^ 2 := by
      field_simp; ring
    linarith
  linarith

theorem solution {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ) (hC : Assumption1 C)
    (q : Fin n → Fin m → ℝ) (hq : IsNash D C Set.univ q) :
    Assumption1 (rightDerivLinearization C q) ∧
      IsNash D (rightDerivLinearization C q) Set.univ q ∧
      ∀ q', IsNash D (rightDerivLinearization C q) Set.univ q' →
        poa D C q ≤ poa D (rightDerivLinearization C q) q' := by
  let lam : Fin n → ℝ := fun i => derivWithin (C i) (Set.Ici (supply q i)) (supply q i)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i =>
    assumption1_rightDeriv_nonneg (hC i).1 (hC i).2.2.1 (hC i).2.2.2
      (Finset.sum_nonneg (fun j _ => (hq.1 i j).1))
  have hCbar_assump : Assumption1 (rightDerivLinearization C q) :=
    assumption1_linearCost lam hlam_nonneg
  have hq_bar : IsNash D (rightDerivLinearization C q) Set.univ q :=
    isNash_rightDerivLinearization D C hC q hq
  refine ⟨hCbar_assump, hq_bar, fun q' hq' => ?_⟩
  have hqq' : q' = q := by
    obtain ⟨⟨q₀, _, huniq⟩, _⟩ := lemma_1 D (rightDerivLinearization C q) hCbar_assump Set.univ
    rw [huniq q' hq', huniq q hq_bar]
  rw [hqq']
  -- Now compare poa D C q and poa D Cbar q
  let Cbar := rightDerivLinearization C q
  let mu : Fin n → ℝ := fun i => lam i * supply q i - C i (supply q i)
  have hsub : ∀ i x, C i (supply q i) + lam i * (x - supply q i) ≤ C i x := fun i =>
    (convex_hasDerivWithinAt_right (hC i).1 (supply q i)).2
  have hmu_nonneg : ∀ i, 0 ≤ mu i := by
    intro i
    have h0 := hsub i 0
    have hc0 : C i 0 = 0 := (hC i).2.2.1 0 (le_refl 0)
    dsimp only [mu]
    linarith
  let M : ℝ := ∑ i, mu i
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun i _ => hmu_nonneg i)
  let Ctilde : Fin n → ℝ → ℝ := fun i s => max (lam i * s - mu i) 0
  have hCtilde_le_C : ∀ i s, Ctilde i s ≤ C i s := by
    intro i s
    apply max_le _ ((hC i).2.2.2 s)
    have hs := hsub i s
    dsimp only [mu]
    linarith
  have hCbar_le_Ctilde : ∀ i s, 0 ≤ s → Cbar i s ≤ Ctilde i s + mu i := by
    intro i s hs
    have h1 : Cbar i s = lam i * s := max_eq_left (mul_nonneg (hlam_nonneg i) hs)
    rw [h1]
    have h2 : lam i * s - mu i ≤ Ctilde i s := le_max_left _ _
    linarith
  have hCbar_at_q : ∀ i, Cbar i (supply q i) = C i (supply q i) + mu i := by
    intro i
    have hsi : 0 ≤ supply q i := Finset.sum_nonneg (fun j _ => (hq.1 i j).1)
    have h1 : Cbar i (supply q i) = lam i * supply q i :=
      max_eq_left (mul_nonneg (hlam_nonneg i) hsi)
    rw [h1]
    dsimp only [mu]
    ring
  set w := socialWelfare D C q
  set wbar := socialWelfare D Cbar q
  set W := efficientWelfare D C Set.univ
  set Wbar := efficientWelfare D Cbar Set.univ
  have hwbar_eq : wbar = w - M := by
    dsimp only [wbar, w, M]
    unfold socialWelfare
    have hsum : ∑ i, Cbar i (supply q i) = (∑ i, C i (supply q i)) + ∑ i, mu i := by
      simp_rw [hCbar_at_q, Finset.sum_add_distrib]
    linarith
  have hwbar_nonneg : 0 ≤ wbar :=
    socialWelfare_nonneg_of_isNash D Cbar (fun i => (hCbar_assump i).2.2.1 0 (le_refl 0)) q hq_bar
  have hw_nonneg : 0 ≤ w := by linarith
  have hbdd_C : BddAbove (socialWelfare D C '' feasibleProfiles Set.univ) :=
    socialWelfare_bddAbove D C (fun i => (hC i).2.2.2) Set.univ
  have hbdd_Cbar : BddAbove (socialWelfare D Cbar '' feasibleProfiles Set.univ) :=
    socialWelfare_bddAbove D Cbar (fun i => (hCbar_assump i).2.2.2) Set.univ
  have hw_le_W : w ≤ W := le_csSup hbdd_C ⟨q, hq.1, rfl⟩
  have hwbar_le_Wbar : wbar ≤ Wbar := le_csSup hbdd_Cbar ⟨q, hq_bar.1, rfl⟩
  have hW_le : W ≤ Wbar + M := by
    have hne : (socialWelfare D C '' feasibleProfiles Set.univ).Nonempty := ⟨w, q, hq.1, rfl⟩
    apply csSup_le hne
    rintro _ ⟨p, hp, rfl⟩
    have hsw_le : socialWelfare D C p ≤ socialWelfare D Cbar p + M := by
      unfold socialWelfare
      have hcost : ∑ i, Cbar i (supply p i) ≤ (∑ i, C i (supply p i)) + M := by
        dsimp only [M]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hspi : 0 ≤ supply p i := Finset.sum_nonneg (fun j _ => (hp i j).1)
        have h1 := hCbar_le_Ctilde i (supply p i) hspi
        have h2 := hCtilde_le_C i (supply p i)
        linarith
      linarith
    have hp_le : socialWelfare D Cbar p ≤ Wbar := le_csSup hbdd_Cbar ⟨p, hp, rfl⟩
    linarith
  -- Now compare poa D C q and poa D Cbar q
  unfold poa
  change (if W = 0 ∧ w = 0 then (1 : ℝ≥0∞) else ENNReal.ofReal W / ENNReal.ofReal w) ≤
    (if Wbar = 0 ∧ wbar = 0 then (1 : ℝ≥0∞) else ENNReal.ofReal Wbar / ENNReal.ofReal wbar)
  by_cases hbar0 : Wbar = 0 ∧ wbar = 0
  · -- If Wbar = 0, then alpha_j <= lam_i for all i, j, so q = 0, so M = 0, so W = 0 and w = 0
    have hWbar0 : Wbar = 0 := hbar0.1
    have halpha_le : ∀ i j, D.α j ≤ lam i := by
      intro i j
      by_contra hlt
      push Not at hlt
      let t : ℝ := (D.α j - lam i) / D.β j
      have ht_pos : 0 < t := div_pos (by linarith) (D.β_pos j)
      let p : Fin n → Fin m → ℝ := fun i' j' => if i' = i ∧ j' = j then t else 0
      have hp_feas : p ∈ feasibleProfiles Set.univ := by
        intro i' j'
        refine ⟨?_, fun hc => False.elim (hc (Set.mem_univ _))⟩
        dsimp only [p]
        split_ifs
        · exact le_of_lt ht_pos
        · exact le_refl 0
      have hp_dem : ∀ j', demand p j' = if j' = j then t else 0 := by
        intro j'
        unfold demand
        by_cases hjj : j' = j
        · subst hjj
          simp [p]
        · simp [p, hjj]
      have hp_sup : ∀ i', supply p i' = if i' = i then t else 0 := by
        intro i'
        unfold supply
        by_cases hii : i' = i
        · subst hii
          simp [p]
        · simp [p, hii]
      have hsw_p : socialWelfare D Cbar p = (D.α j - lam i) ^ 2 / (2 * D.β j) := by
        unfold socialWelfare
        simp_rw [integral_price_l2, hp_dem, hp_sup]
        have hsum1 : ∑ j', (D.α j' * (if j' = j then t else 0) -
            D.β j' * (if j' = j then t else 0) ^ 2 / 2) = D.α j * t - D.β j * t ^ 2 / 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have h0 : ∑ j' ∈ Finset.univ.erase j,
              (D.α j' * (if j' = j then t else 0) -
                D.β j' * (if j' = j then t else 0) ^ 2 / 2) = 0 := by
            apply Finset.sum_eq_zero
            intro j' hj'
            simp [Finset.ne_of_mem_erase hj']
          rw [h0, add_zero, if_pos rfl]
        have hsum2 : ∑ i', Cbar i' (if i' = i then t else 0) = lam i * t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : ∑ i' ∈ Finset.univ.erase i, Cbar i' (if i' = i then t else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i' hi'
            rw [if_neg (Finset.ne_of_mem_erase hi')]
            exact (hCbar_assump i').2.2.1 0 (le_refl 0)
          rw [h0, add_zero, if_pos rfl]
          exact max_eq_left (mul_nonneg (hlam_nonneg i) (le_of_lt ht_pos))
        rw [hsum1, hsum2]
        dsimp only [t]
        have hb : D.β j ≠ 0 := ne_of_gt (D.β_pos j)
        field_simp
        ring
      have hle_Wbar : socialWelfare D Cbar p ≤ Wbar := le_csSup hbdd_Cbar ⟨p, hp_feas, rfl⟩
      have hpos_sw : 0 < (D.α j - lam i) ^ 2 / (2 * D.β j) :=
        div_pos (sq_pos_of_pos (by linarith)) (by linarith [D.β_pos j])
      linarith
    have hq_zero : ∀ i j, q i j = 0 := by
      intro i j
      by_contra hne
      have hpos : 0 < q i j := lt_of_le_of_ne (hq.1 i j).1 (Ne.symm hne)
      have hstat := (nash_stationarity D C hC q hq i j).2 hpos
      have hd_pos : 0 < demand q j := by
        have : q i j ≤ demand q j :=
          Finset.single_le_sum (fun k _ => (hq.1 k j).1) (Finset.mem_univ i)
        linarith
      have hle_a := halpha_le i j
      have hb := D.β_pos j
      nlinarith
    have hM0 : M = 0 := by
      dsimp only [M, mu]
      apply Finset.sum_eq_zero
      intro i _
      have hsi0 : supply q i = 0 := by
        unfold supply
        exact Finset.sum_eq_zero (fun j _ => hq_zero i j)
      rw [hsi0, mul_zero, (hC i).2.2.1 0 (le_refl 0), sub_zero]
    have hW0 : W = 0 := le_antisymm (by linarith) (by linarith)
    have hw0 : w = 0 := by linarith [hbar0.2]
    rw [if_pos ⟨hW0, hw0⟩, if_pos hbar0]
  · rw [if_neg hbar0]
    by_cases hC0 : W = 0 ∧ w = 0
    · rw [if_pos hC0]
      by_cases hwbar0 : wbar = 0
      · have hWbar_pos : 0 < Wbar := lt_of_le_of_ne (by linarith)
          (fun h => hbar0 ⟨h.symm, hwbar0⟩)
        rw [hwbar0, ENNReal.ofReal_zero, ENNReal.div_zero (by simp [hWbar_pos])]
        exact le_top
      · have hwbar_pos : 0 < wbar := lt_of_le_of_ne hwbar_nonneg (Ne.symm hwbar0)
        rw [← ENNReal.ofReal_div_of_pos hwbar_pos]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hwbar_pos).mpr hwbar_le_Wbar)
    · rw [if_neg hC0]
      by_cases hwbar0 : wbar = 0
      · have hWbar_pos : 0 < Wbar := lt_of_le_of_ne (by linarith)
          (fun h => hbar0 ⟨h.symm, hwbar0⟩)
        rw [hwbar0, ENNReal.ofReal_zero, ENNReal.div_zero (by simp [hWbar_pos])]
        exact le_top
      · have hwbar_pos : 0 < wbar := lt_of_le_of_ne hwbar_nonneg (Ne.symm hwbar0)
        have hw_pos : 0 < w := by linarith
        rw [← ENNReal.ofReal_div_of_pos hw_pos, ← ENNReal.ofReal_div_of_pos hwbar_pos]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ hw_pos hwbar_pos]
        nlinarith
