-- Prove2me | solution 1 for RamanujanNotebooks.entry_23_13_landau
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:51:06.278183+00:00
-- url     : https://prove2.me/submissions/05031ad5-8539-4b12-aece-81f9c1f7d355

import Mathlib
import Definitions.hex_b0.hex_ae.Def_RamanujanNotebooks_ch23_ch23SumTwoSqCount

open RamanujanNotebooks

open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform Real
noncomputable section
set_option maxHeartbeats 1200000

namespace Landau

-- Euler factors
private def b (n : ℕ) : ℝ := if ∃ a c : ℕ, n = a ^ 2 + c ^ 2 then 1 else 0

private lemma b_bounds (n : ℕ) : b n ∈ Icc (0 : ℝ) 1 := by
  unfold b
  split <;> simp

private lemma b_mul {m n : ℕ} (hc : m.Coprime n) : b (m*n) = b m * b n := by
  have h1 : b 1 = 1 := if_pos ⟨0, 1, rfl⟩
  by_cases hm : m = 0
  · subst m; simp at hc; simp [hc, h1]
  by_cases hn : n = 0
  · subst n; simp at hc; simp [hc, h1]
  let Q (n : ℕ) := ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (n.factorization p)
  have h (k : ℕ) : (∃ a c : ℕ, k = a ^ 2 + c ^ 2) ↔ Q k := by
    rw [Nat.eq_sq_add_sq_iff]
    exact forall_congr' fun p => forall_congr' fun hp => by
      rw [Nat.factorization_def k (Nat.prime_of_mem_primeFactors hp)]
  have H : Q (m*n) ↔ Q m ∧ Q n := by
    unfold Q
    rw [Nat.primeFactors_mul hm hn, Finset.forall_mem_union, Nat.factorization_mul hm hn]
    apply and_congr
    · refine forall_congr' fun p => forall_congr' fun hp => ?_
      have hnd := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
        (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    · refine forall_congr' fun p => forall_congr' fun hp => ?_
      have hnd := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
        (hc.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  unfold b
  split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto

private lemma b_pow (p : Nat.Primes) (k : ℕ) :
    b (p.val ^ k) = if p.val % 4 = 3 ∧ ¬Even k then 0 else 1 := by
  by_cases h : k = 0
  · simp [h, b, show ∃ a c : ℕ, 1 = a^2 + c^2 from ⟨0,1,rfl⟩]
  have H : (∃ a c : ℕ, p.val ^ k = a ^ 2 + c ^ 2) ↔ (p.val % 4 = 3 → Even k) := by
    simp [Nat.eq_sq_add_sq_iff, Nat.primeFactors_prime_pow h p.property,
      ← Nat.factorization_def _ p.property, p.property.factorization_pow]
  unfold b
  split_ifs with h₁ h₂ h₂
  · exact (h₂.2 (H.mp h₁ h₂.1)).elim
  · rfl
  · rfl
  · exact (h₁ (H.mpr fun h₃ => by_contra fun h₄ => h₂ ⟨h₃,h₄⟩)).elim

private def j (n : ℕ) : ℂ := if ∀ p ∈ n.primeFactors, p % 4 = 3 then 1 else 0

private lemma j_bound (n : ℕ) (_ : n ≠ 0) : ‖j n‖ ≤ 1 := by
  unfold j; split <;> simp

private lemma euler {f : ℕ → ℂ} (h1 : f 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n)
    (hb : ∀ n, n ≠ 0 → ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, f (p.val ^ k) * ((p.val : ℂ) ^ (-s)) ^ k)
      (LSeries f s) := by
  let r := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have E (n : ℕ) : LSeries.term f s n = f n * r n := by
    simp [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), div_eq_mul_inv, r,
      riemannZetaSummandHom, cpow_neg]
  refine (EulerProduct.eulerProduct_hasProd (f := LSeries.term f s) ?_ ?_
    (Summable.norm (LSeriesSummable_of_bounded_of_one_lt_re hb hs)) (LSeries.term_zero ..)).congr_fun ?_
  · simp [h1]
  · intro m n h
    rw [E, E, E, hm h, map_mul, mul_mul_mul_comm]
  · exact fun p => tsum_congr fun k => by rw [E, map_pow]; rfl

private lemma prime_lt (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_re_ne_zero _ (by simp [hs.ne']), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)

private lemma prod_j {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      if p.val % 4 = 3 then (1 - (p.val : ℂ) ^ (-s))⁻¹ else 1) (LSeries j s) := by
  have jm {m n : ℕ} (hc : m.Coprime n) : j (m*n) = j m * j n := by
    unfold j
    simp only [hc.primeFactors_mul, Finset.forall_mem_union]
    split_ifs <;> first | rfl | simp
    all_goals tauto
  refine (euler (by simp [j]) jm j_bound hs).congr_fun fun p => ?_
  split
  · rename_i hp
    rw [← tsum_geometric_of_norm_lt_one (prime_lt p (by linarith : 0 < s.re))]
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [j, hk]
    · simp [j, Nat.primeFactors_prime_pow hk p.property, hp]
  · rename_i hp
    rw [tsum_eq_single 0]
    · simp [j]
    · intro k hk
      simp [j, Nat.primeFactors_prime_pow hk p.property, hp]

private lemma j_ne {s : ℂ} (hs : 1 < s.re) : LSeries j s ≠ 0 := by
  let u (p : Nat.Primes) := if p.val % 4 = 3 then -((p.val : ℂ) ^ (-s)) else 0
  have hu : Summable (fun p => ‖u p‖) := by
    refine ((summable_riemannZetaSummand hs).comp_injective Nat.Primes.coe_nat_injective).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    change ‖u p‖ ≤ ‖(p.val : ℂ) ^ (-s)‖
    unfold u; split <;> simp
  have H := (prod_j hs).mul (multipliable_one_add_of_summable hu).hasProd
  have e : LSeries j s * ∏' p, (1 + u p) = 1 := by
    apply H.unique
    refine (hasProd_one (α := ℂ) (β := Nat.Primes)).congr_fun fun p => ?_
    unfold u; split
    · rw [← sub_eq_add_neg, inv_mul_cancel₀]
      exact sub_ne_zero.mpr fun he => (prime_lt p (show 0 < s.re by linarith)).ne
        (by rw [← he, norm_one])
    · simp
  exact left_ne_zero_of_mul_eq_one e

private lemma prod_b {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => if p.val % 4 = 3 then
      (1 - ((p.val : ℂ) ^ (-s)) ^ 2)⁻¹ else (1 - (p.val : ℂ) ^ (-s))⁻¹)
      (LSeries (fun n => (b n : ℂ)) s) := by
  have hb (n : ℕ) (_ : n ≠ 0) : ‖(b n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (b_bounds n).1]; exact (b_bounds n).2
  refine (euler (by simp [b, show ∃ a c : ℕ, 1 = a^2 + c^2 from ⟨0,1,rfl⟩])
    (fun {_ _} h => by rw [b_mul h, ofReal_mul]) hb hs).congr_fun fun p => ?_
  have h := prime_lt p (show 0 < s.re by linarith)
  symm
  apply HasSum.tsum_eq
  split
  · rename_i hp
    rw [← add_zero (1 - _ : ℂ)⁻¹]
    apply HasSum.even_add_odd
    · refine (hasSum_geometric_of_norm_lt_one (show ‖((p.val : ℂ) ^ (-s)) ^ 2‖ < 1 by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (by decide))).congr_fun fun k => ?_
      rw [b_pow]; simp [hp, pow_mul]
    · refine hasSum_zero.congr_fun fun k => ?_
      simp [b_pow, hp]
  · rename_i hp
    exact (hasSum_geometric_of_norm_lt_one h).congr_fun fun k => by simp [b_pow, hp]

-- The odd character modulo four
private def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_val (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

private lemma chi_ne : chi ≠ 1 := by
  intro h
  have H := chi_val 3
  rw [h, MulChar.one_apply (by decide : IsUnit ((3 : ℕ) : ZMod 4))] at H
  norm_num at H

private def alt (x : ℝ) (n : ℕ) := ((2*n+1 : ℝ) ^ x)⁻¹

private lemma chi_sum {x : ℝ} (hx : 1 < x) :
    HasSum (fun n : ℕ => (-1 : ℂ)^n * (alt x n : ℂ)) (chi.LFunction x) := by
  have h : 1 < (x : ℂ).re := hx
  let f := LSeries.term (fun n => chi n) (x : ℂ)
  have hs : Summable f := ZMod.LSeriesSummable_of_one_lt_re chi h
  have he (n : ℕ) : f (2*n) = 0 := by
    simp [f, LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h), chi_val]
  have ho := hs.comp_injective (i := fun n => 2*n+1) (by intro a b h; dsimp at h; omega)
  have H := tsum_even_add_odd (f := f) (by simp [he]) ho
  simp only [he, tsum_zero, zero_add] at H
  rw [chi.LFunction_eq_LSeries h]
  change HasSum _ (∑' n, f n)
  rw [← H]
  refine ho.hasSum.congr_fun fun n => ?_
  have ho' : (2*n+1) % 2 = 1 := by omega
  change _ = LSeries.term (fun m => chi m) (x : ℂ) (2*n+1)
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h), chi, MulChar.ringHomComp_apply,
    ZMod.χ₄_eq_neg_one_pow ho', show (2*n+1)/2 = n by omega, map_pow, map_neg, map_one]
  simp [alt, ofReal_cpow (by positivity : 0 ≤ 2*(n:ℝ)+1), div_eq_mul_inv]

private lemma chi_one : chi.LFunction 1 = (π : ℂ) / 4 := by
  let S (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, (-1 : ℝ)^i * alt x i
  have ct (k : ℕ) : Continuous (S k) := by
    unfold S alt
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.rpow continuous_id (fun _ => .inl (by positivity))).inv₀
        (by intro; dsimp; positivity))
  have ht : Tendsto (fun x : ℝ => chi.LFunction x) (𝓝[>] 1) (𝓝 (chi.LFunction 1)) := by
    simpa [Function.comp_def] using ((DirichletCharacter.differentiable_LFunction chi_ne).continuous.comp
      continuous_ofReal).continuousWithinAt (x := (1 : ℝ)) (s := Ioi 1) |>.tendsto
  have he (x : ℝ) (hx : 1 < x) :
      Tendsto (fun k => (S k x : ℂ)) atTop (𝓝 (chi.LFunction x)) := by
    simpa [S, ofReal_sum] using (chi_sum hx).tendsto_sum_nat
  have ha (x : ℝ) (hx : 1 < x) : Antitone (alt x) := by
    intro i j hij
    unfold alt
    have : 0 ≤ x := by linarith
    gcongr
  have hl : Tendsto (fun k => S k 1) atTop (𝓝 (π / 4)) := by
    simpa [S, alt, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have hr (x : ℝ) (hx : 1 < x) : Tendsto (fun k => S k x) atTop (𝓝 (chi.LFunction x).re) :=
    continuous_re.continuousAt.tendsto.comp (he x hx)
  have hr' := continuous_re.continuousAt.tendsto.comp ht
  have lower (k : ℕ) : S (2*k) 1 ≤ (chi.LFunction 1).re := by
    refine le_of_tendsto_of_tendsto ((ct _).continuousWithinAt.tendsto) hr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using
      Antitone.alternating_series_le_tendsto (hr x hx) (ha x hx) k
  have upper (k : ℕ) : (chi.LFunction 1).re ≤ S (2*k+1) 1 := by
    refine le_of_tendsto_of_tendsto hr' ((ct _).continuousWithinAt.tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using
      Antitone.tendsto_le_alternating_series (hr x hx) (ha x hx) k
  have hi : (chi.LFunction 1).im = 0 := by
    refine tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp ht) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact tendsto_nhds_unique (f := fun k => (S k x : ℂ).im) tendsto_const_nhds
      (continuous_im.continuousAt.tendsto.comp (he x hx))
  rw [← ofReal_ofNat, ← ofReal_div]
  apply Complex.ext _ hi
  exact le_antisymm
    (ge_of_tendsto (hl.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)) (Eventually.of_forall upper))
    (le_of_tendsto (hl.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)) (Eventually.of_forall lower))

private lemma factor {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (b n : ℂ)) s ^ 2 =
      riemannZeta s * chi.LFunction s * LSeries j (2*s) * (1 - (2 : ℂ) ^ (-s))⁻¹ := by
  have h2 : 1 < (2*s).re := by simp; linarith
  rw [sq, chi.LFunction_eq_LSeries hs]
  apply ((prod_b hs).mul (prod_b hs)).unique
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ((((riemannZeta_eulerProduct_hasProd hs).mul (chi.LSeries_eulerProduct_hasProd hs)).mul
    (prod_j h2)).mul (hasProd_ite_eq two (1 - (2 : ℂ)^(-s))⁻¹)).congr_fun fun p => ?_
  rw [chi_val, show -(2*s) = ((2 : ℕ) : ℂ)*(-s) by push_cast; ring, cpow_nat_mul]
  rcases p.property.eq_two_or_odd with h | h
  · have hp : p = two := Subtype.ext h
    rw [if_pos hp]
    simp [hp, two]
  · have hp : p ≠ two := by intro e; rw [e] at h; exact absurd h (by decide)
    rcases show p.val % 4 = 1 ∨ p.val % 4 = 3 by omega with h4 | h4
    · simp [hp, h, h4]
    · simp only [hp, h, h4, ↓reduceIte, Nat.reduceEqDiff, neg_one_mul, sub_neg_eq_add, mul_one]
      rw [← mul_inv (1 - (p.val : ℂ)^(-s)) (1 + (p.val : ℂ)^(-s)),
        show (1 - (p.val : ℂ)^(-s)) * (1 + (p.val : ℂ)^(-s)) =
        1 - ((p.val : ℂ)^(-s))^2 by ring]


-- Laplace transforms on the right half-plane
private def lap (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (f t : ℂ) * exp (-z * t)

private def growth (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 < t → |f t| ≤ t ^ a

private lemma growth.mul_t {f : ℝ → ℝ} (hf : growth f) : growth (fun t => t * f t) := by
  obtain ⟨hm, a, ha, hb⟩ := hf
  refine ⟨measurable_id.mul hm, 1+a, by linarith, fun t ht => ?_⟩
  rw [abs_mul, abs_of_pos ht, Real.rpow_add ht, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (hb t ht) ht.le

private lemma lap_norm (f : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ‖(f t : ℂ) * exp (-z * t)‖ = |f t| * Real.exp (-z.re * t) := by
  simp [norm_exp]

private lemma lap_int {f : ℝ → ℝ} (hf : growth f) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (f t : ℂ) * exp (-z * t)) (Ioi 0) := by
  obtain ⟨hm, a, ha, hb⟩ := hf
  have hu := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a) zero_lt_one hz
  simp only [Real.rpow_one] at hu
  refine Integrable.mono' hu (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [lap_norm]
  exact mul_le_mul_of_nonneg_right (hb t ht) (Real.exp_pos _).le

private lemma lap_diff {f : ℝ → ℝ} (hf : growth f) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (lap f) (-lap (fun t => t * f t) z) z := by
  have hm := hf.1
  let d (w : ℂ) (t : ℝ) := -(((t * f t : ℝ) : ℂ) * exp (-w * t))
  have hz' : 0 < ((z.re/2 : ℝ) : ℂ).re := half_pos hz
  have hu := Integrable.norm (lap_int hf.mul_t hz')
  have hn : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z := (isOpen_re_gt _).mem_nhds (half_lt_self hz)
  unfold lap
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := d)
    (F := fun w t => (f t : ℂ) * exp (-w * t)) (μ := volume.restrict (Ioi 0)) hn
    (.of_forall fun w => by fun_prop) (lap_int hf hz) (by unfold d; fun_prop) ?_ hu ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    change z.re/2 < w.re at hw
    change 0 < t at ht
    unfold d
    rw [norm_neg, lap_norm (fun t => t * f t), lap_norm (fun t => t * f t), ofReal_re]
    gcongr
  · exact ae_of_all _ fun t w _ => by
      convert! ((((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp).const_mul (f t : ℂ)) using 1
      simp only [d, ofReal_mul, Pi.neg_apply]; ring

private lemma lap_real (f : ℝ → ℝ) (r : ℝ) :
    lap f r = ↑(∫ t in Ioi (0 : ℝ), f t * Real.exp (-(r*t))) := by
  rw [lap, ← integral_complex_ofReal]
  simp [ofReal_exp]

private lemma lap_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 < t → 0 ≤ f t) (r : ℝ) :
    0 ≤ (lap f r).re ∧ (lap f r).im = 0 := by
  rw [lap_real, ofReal_re, ofReal_im]
  exact ⟨setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (hf t ht) (Real.exp_pos _).le, rfl⟩

private lemma sqrt_growth : growth Real.sqrt := by
  refine ⟨by fun_prop, 1/2, by norm_num, fun t _ => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

private lemma model_real {r : ℝ} (hr : 0 < r) :
    lap Real.sqrt r ^ 2 * (r : ℂ) ^ 3 = π / 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 1/2+1) hr
  rw [add_sub_cancel_right, Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq] at h
  simp_rw [← Real.sqrt_eq_rpow] at h
  rw [lap_real, h, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_ofNat, ← ofReal_div]
  congr 1
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), show ((1:ℝ)/2+1)*(↑(2:ℕ)) = 3 by norm_num,
    Real.rpow_ofNat, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp
  ring

private lemma lap_cont {f : ℝ → ℝ} (hf : growth f) {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (lap f) z := (lap_diff hf hz).continuousAt

private lemma model_sq {z : ℂ} (hz : 0 < z.re) :
    lap Real.sqrt z ^ 2 * z ^ 3 = π / 4 := by
  have hd : DifferentiableOn ℂ (lap Real.sqrt) {w : ℂ | 0 < w.re} :=
    fun w hw => (lap_diff sqrt_growth hw).differentiableAt.differentiableWithinAt
  have ha := ((hd.pow 2).mul (differentiableOn_id.pow 3)).analyticOnNhd (isOpen_re_gt 0)
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_ofReal.continuousWithinAt (x := (1 : ℝ)) (s := Ioi 1)).tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact show (r:ℂ) ≠ 1 by exact_mod_cast (show 1 < r from hr).ne'
  refine ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (π:ℂ)/4)
    analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected (show 0 < (1:ℂ).re from zero_lt_one)
    (ht.frequently ?_) hz
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr using model_real (zero_lt_one.trans hr)

private lemma model_ne {z : ℂ} (hz : 0 < z.re) : lap Real.sqrt z ≠ 0 := by
  intro h
  have H := model_sq hz
  rw [h, zero_pow (by decide), zero_mul] at H
  exact (div_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') (by norm_num : (4:ℂ) ≠ 0)) H.symm

private lemma model_scale {z : ℂ} (y : ℝ) (hy : 0 < y) :
    lap Real.sqrt (z/y) = (y * Real.sqrt y : ℂ) * lap Real.sqrt z := by
  let g (t : ℝ) := (Real.sqrt t : ℂ) * exp (-(z/y)*t)
  have H := integral_comp_mul_left_Ioi g 0 hy
  rw [mul_zero] at H
  change (∫ t in Ioi (0:ℝ), g t) = _
  rw [← smul_inv_smul₀ hy.ne' (∫ t in Ioi (0:ℝ), g t), ← H, lap, ← integral_const_mul,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [g, Real.sqrt_mul hy.le, ofReal_mul, Complex.real_smul]
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show -(z/y)*(y*t : ℂ) = -z*t by field_simp]
  ring

-- The transform of the counting function
private def B (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n

private lemma count_eq {x : ℝ} (hx : 0 ≤ x) : (ch23SumTwoSqCount x : ℝ) = B x := by
  let s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∃ a c : ℕ, n = a ^ 2 + c ^ 2)
  have E : {n : ℕ | 0 < n ∧ (n:ℝ) ≤ x ∧ ∃ a c : ℕ, n = a^2 + c^2} = (s : Set ℕ) := by
    ext n
    simp only [s, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hx, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  unfold ch23SumTwoSqCount B b
  change (Nat.card ↥{n : ℕ | 0 < n ∧ (n:ℝ) ≤ x ∧ ∃ a c, n = a^2 + c^2} : ℝ) = _
  rw [Nat.card_coe_set_eq {n : ℕ | 0 < n ∧ (n:ℝ) ≤ x ∧ ∃ a c : ℕ, n = a^2 + c^2},
    E, Set.ncard_coe_finset, Finset.sum_boole]

private lemma sum_bound (k : ℕ) : (∑ n ∈ Finset.Icc 1 k, b n) ∈ Icc (0:ℝ) k := by
  refine ⟨Finset.sum_nonneg fun n _ => (b_bounds n).1, ?_⟩
  exact (Finset.sum_le_sum fun n (_ : n ∈ Finset.Icc 1 k) => (b_bounds n).2).trans
    (by simp [Nat.card_Icc])

private lemma B_mono : Monotone B := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h))
    fun n _ _ => (b_bounds n).1

private def a (t : ℝ) := B (Real.exp t) * Real.exp (-t)
private def A (t : ℝ) := t * a t

private lemma a_nonneg (t : ℝ) : 0 ≤ a t :=
  mul_nonneg (sum_bound _).1 (Real.exp_pos _).le

private lemma a_growth : growth a := by
  refine ⟨(B_mono.measurable.comp Real.measurable_exp).mul (by fun_prop), 0, le_rfl, fun t _ => ?_⟩
  rw [abs_of_nonneg (a_nonneg _), a, Real.rpow_zero, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  exact (sum_bound _).2.trans (Nat.floor_le (Real.exp_pos _).le)

private lemma a_lap {z : ℂ} (hz : 0 < z.re) :
    LSeries (fun n => (b n : ℂ)) (1+z) = (1+z) * lap a z := by
  have H : (fun k => ∑ n ∈ Finset.Icc 1 k, b n) =O[atTop] fun k => (k : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun k => ?_
    simpa [abs_of_nonneg (sum_bound k).1] using (sum_bound k).2
  have h : 1 < (1+z).re := by simp [hz]
  rw [LSeries_eq_mul_integral_of_nonneg b zero_le_one h H (fun n => (b_bounds n).1),
    show Ioi (1:ℝ) = Real.exp '' Ioi 0 by rw [Real.image_exp_Ioi, Real.exp_zero],
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hn := ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, cpow_def_of_ne_zero hn,
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ← ofReal_sum]
  change _ * ((B (Real.exp t) : ℂ) * _) = _
  simp only [a, ofReal_mul, ofReal_exp, ofReal_neg]
  rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
  ring_nf

-- Remove the pole before taking a logarithmic derivative.
private def Z := Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1

private lemma Z_analytic : Differentiable ℂ Z := by
  intro s
  by_cases hs : s = 1
  · subst s
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h : w ≠ 1 := hw
      apply DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta h)))
      filter_upwards [eventually_ne_nhds h] with v hv using Function.update_of_ne hv ..
    · simpa only [Z, continuousAt_update_same] using riemannZeta_residue_one
  · apply DifferentiableAt.congr_of_eventuallyEq
      (((differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta hs)))
    filter_upwards [eventually_ne_nhds hs] with v hv using Function.update_of_ne hv ..

private def G (z : ℂ) :=
  Z (1+z) * chi.LFunction (1+z) * LSeries j (2*(1+z)) /
    ((1 - (2:ℂ)^(-(1+z))) * (1+z)^2)

private lemma G_regular {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ G z ∧ G z ≠ 0 := by
  have h1 : 1 ≤ (1+z).re := by simp [hz]
  have h2 : 1 < (2*(1+z)).re := by simp; linarith
  have hn : 1+z ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  have hp : 1 - (2:ℂ)^(-(1+z)) ≠ 0 := by
    have ht := prime_lt (⟨2,Nat.prime_two⟩ : Nat.Primes) (zero_lt_one.trans_le h1)
    norm_num only [Nat.cast_ofNat] at ht
    exact sub_ne_zero.mpr fun h => ht.ne (by rw [← h, norm_one])
  have hj : AnalyticAt ℂ (LSeries j) (2*(1+z)) :=
    LSeries_analyticOnNhd j _ (lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun _ h =>
        LSeriesSummable_of_bounded_of_one_lt_re j_bound h) (EReal.coe_lt_coe_iff.mpr h2))
  constructor
  · have ha : AnalyticAt ℂ (fun w : ℂ => 1+w) z := analyticAt_const.fun_add analyticAt_id
    refine ((((Z_analytic.analyticAt _).comp ha).fun_mul
      (((DirichletCharacter.differentiable_LFunction chi_ne).analyticAt _).comp ha)).fun_mul
      (hj.comp (f := fun w : ℂ => 2*(1+w)) (analyticAt_const.fun_mul ha))).fun_div
        ((analyticAt_const.fun_sub (analyticAt_const.cpow ha.neg ?_)).fun_mul (ha.fun_pow 2))
        (mul_ne_zero hp (pow_ne_zero 2 hn))
    exact Or.inl (by norm_num)
  · have hZ : Z (1+z) ≠ 0 := by
      by_cases h : 1+z = 1
      · simp [Z,h]
      · rw [Z, Function.update_of_ne h]
        exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re h1)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hZ
      (chi.LFunction_ne_zero_of_one_le_re (.inl chi_ne) h1)) (j_ne h2))
      (mul_ne_zero hp (pow_ne_zero 2 hn))

private lemma G_eq {z : ℂ} (hz : 0 < z.re) : G z = z * lap a z ^ 2 := by
  have h : 1 < (1+z).re := by simp [hz]
  have hn : 1+z ≠ 1 := by intro e; rw [e] at h; simp at h
  have H := factor h
  rw [a_lap hz] at H
  rw [G, Z, Function.update_of_ne hn, add_sub_cancel_left, div_mul_eq_div_div,
    div_eq_mul_inv _ (1 - _), show z * riemannZeta (1+z) * _ * _ * _ =
      z * (riemannZeta (1+z) * chi.LFunction (1+z) * LSeries j (2*(1+z)) *
        (1 - (2:ℂ)^(-(1+z)))⁻¹) by ring, ← H]
  have := ne_zero_of_one_lt_re h
  field_simp

private def Q (z : ℂ) := (G z - z * deriv G z)^2 / (G z * π)
private def R (z : ℂ) := lap A z / lap Real.sqrt z

private lemma Q_cont {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt Q z := by
  obtain ⟨ha, hn⟩ := G_regular hz
  exact ((ha.continuousAt.sub (continuousAt_id.mul ha.deriv.continuousAt)).pow 2).div
    (ha.continuousAt.mul continuousAt_const) (mul_ne_zero hn (ofReal_ne_zero.mpr Real.pi_pos.ne'))

private lemma R_sq {z : ℂ} (hz : 0 < z.re) : R z ^ 2 = Q z := by
  have hd : deriv G z = lap a z ^ 2 + z * (2 * lap a z * (-lap A z)) := by
    have h : G =ᶠ[𝓝 z] fun w => w * lap a w ^ 2 := by
      filter_upwards [(isOpen_re_gt 0).mem_nhds hz] with w hw using G_eq hw
    rw [h.deriv_eq]
    simpa [A] using! ((hasDerivAt_id' z).mul ((lap_diff a_growth hz).pow 2)).deriv
  rw [R, Q, div_pow, div_eq_div_iff (pow_ne_zero 2 (model_ne hz))
    (mul_ne_zero (G_regular hz.le).2 (ofReal_ne_zero.mpr Real.pi_pos.ne')), hd, G_eq hz]
  linear_combination -4 * z * lap a z ^ 2 * lap A z ^ 2 * model_sq hz

private lemma R_cont {z : ℂ} (hz : 0 < z.re) : ContinuousAt R z :=
  (lap_cont a_growth.mul_t hz).div (lap_cont sqrt_growth hz) (model_ne hz)

private lemma R_real (r : ℝ) : 0 ≤ (R r).re := by
  have h := lap_nonneg (f := A) (fun t ht => mul_nonneg ht.le (a_nonneg _)) r
  have k := lap_nonneg (f := Real.sqrt) (fun t _ => Real.sqrt_nonneg _) r
  rw [R, div_re, h.2, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg h.1 k.1) (normSq_nonneg _)

-- Positivity on the real axis fixes the sign on a connected half-disc.
private lemma R_limit {K : ℝ} (hk : 0 < K) (hq : Q 0 = (K:ℂ)^2) :
    Tendsto R (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 K) := by
  let S := {z : ℂ | 0 < z.re}
  have h0 : 0 < (Q 0).re := by rw [hq, ← ofReal_pow, ofReal_re]; positivity
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp
    ((continuous_re.continuousAt.comp (Q_cont (z := 0) le_rfl)).eventually (lt_mem_nhds h0))
  let U := Metric.ball (0:ℂ) δ ∩ S
  have hc : IsPreconnected U := ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hr : ((δ/2:ℝ):ℂ) ∈ U := by
    refine ⟨?_, half_pos hd⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (half_pos hd).le]
    exact half_lt_self hd
  have hs (z : ℂ) (hz : z ∈ U) : 0 ≤ (R z).re := by
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := hc.intermediate_value hz hr
      (f := fun w => (R w).re) (fun w hw =>
        (continuous_re.continuousAt.comp (R_cont hw.2)).continuousWithinAt)
      (show (0:ℝ) ∈ Icc _ _ from ⟨h.le, R_real _⟩)
    have H : 0 < (Q w).re := he hw.1
    change (R w).re = 0 at hw'
    rw [← R_sq hw.2, sq, mul_re, hw'] at H
    nlinarith [sq_nonneg (R w).im]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (Q_cont (z := 0) le_rfl).tendsto
  rw [hq] at ht
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0:ℂ) hd),
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp ht (ε*K) (by positivity))] with z hz hz'
  have hm : z ∈ U := by exact ⟨hz.2,hz.1⟩
  have hb : K ≤ ‖R z + K‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, ofReal_re]; exact le_add_of_nonneg_left (hs z hm)
  rw [dist_eq_norm, ← R_sq hm.2, sq_sub_sq, norm_mul, mul_comm] at hz'
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt hz')
    hk.le

-- A nonnegative integrable kernel with compact frequency support.
private lemma kernel :
    ∃ (φ : ℝ → ℂ) (k : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      Integrable k ∧ (∀ u, 0 ≤ k u) ∧ 0 < (∫ u, k u) ∧ ∀ u, 𝓕 φ u = k u := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g : ℝ → ℂ := fun u => b u
  have hc : HasCompactSupport g := b.hasCompactSupport.comp_left ofReal_zero
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) g := ofRealCLM.contDiff.comp b.contDiff
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  let f := hc.toSchwartzMap hd
  have hsq : Integrable (fun u => ‖𝓕 g u‖ ^ 2) :=
    by simpa only [SchwartzMap.fourier_coe] using!
      ((𝓕 f).memLp (↑(2:ℕ)) volume).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  let m := ContinuousLinearMap.mul ℂ ℂ
  refine ⟨convolution g g m volume, fun u => ‖𝓕 g u‖^2,
    hc.continuous_convolution_right m hi.locallyIntegrable hd.continuous,
    hc.convolution m hc, hsq, fun _ => sq_nonneg _, ?_, ?_⟩
  · change 0 < ∫ u, ‖𝓕 f u‖ ^ 2
    rw [SchwartzMap.integral_norm_sq_fourier]
    change 0 < ∫ u, ‖g u‖ ^ 2
    refine integral_pos_of_integrable_nonneg_nonzero (x := (0:ℝ))
      (hd.continuous.norm.pow 2) (by exact
        (f.memLp (↑(2:ℕ)) volume).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
      (fun _ => sq_nonneg _) ?_
    simp [g, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  · intro u
    have e : (starRingEnd ℂ) (𝓕 g u) = 𝓕 g u := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
        ← integral_neg_eq_self (fun v : ℝ => exp (↑(-2 * π * v * u) * I) • g v) volume]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp [g, b.neg, ← exp_conj, smul_eq_mul, map_ofNat]
    rw [Real.fourier_mul_convolution_eq hi hi, ofReal_pow, ← conj_mul', e]

-- Fourier inversion at scale y
private def w (x : ℝ) : ℂ := 1 + ↑(2*π*x) * I
private def phase (x : ℝ) : ℂ := exp (↑(2*π*x) * I)
private def tilt (f : ℝ → ℝ) (r : ℝ) :=
  (Ioi (0:ℝ)).indicator (fun t => f t * Real.exp (-(r*t)))
private def H (y t : ℝ) := tilt A (1/y) t / √y

private lemma w_re (x : ℝ) : (w x).re = 1 := by simp [w]
private lemma w_pos (x : ℝ) : 0 < (w x).re := by rw [w_re]; norm_num
private lemma wy_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < (w x / y).re := by
  rw [div_ofReal_re, w_re]; positivity

private lemma tilt_int {f : ℝ → ℝ} (hf : growth f) {r : ℝ} (hr : 0 < r) :
    Integrable (tilt f r) := by
  have h := Integrable.re (lap_int hf (z := (r : ℂ)) hr)
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  simp only [← ofReal_neg, ← ofReal_mul, ← ofReal_exp] at h
  simpa only [neg_mul] using! h

private lemma H_int {y : ℝ} (hy : 0 < y) : Integrable (H y) :=
  (tilt_int a_growth.mul_t (one_div_pos.mpr hy)).div_const _

private lemma tilt_ft (f : ℝ → ℝ) (r x : ℝ) :
    𝓕 (fun t => (tilt f r t : ℂ)) x = lap f (r + ↑(2*π*x) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, lap, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  unfold tilt
  by_cases ht : t ∈ Ioi (0:ℝ)
  · dsimp only
    rw [indicator_of_mem ht, indicator_of_mem ht, ofReal_mul (f t), ofReal_exp, smul_eq_mul,
      mul_left_comm, ← exp_add]
    push_cast; ring_nf
  · simp [ht]

private lemma H_ft (x : ℝ) {y : ℝ} (hy : 0 < y) :
    𝓕 (fun t => (H y t : ℂ)) (x/y) =
      y * (R (w x/y) * lap Real.sqrt (w x)) := by
  have ht := tilt_ft A (1/y) (x/y)
  rw [show (↑(1/y:ℝ) + ↑(2*π*(x/y)) * I : ℂ) = w x / y by
    unfold w; push_cast; ring] at ht
  calc
    _ = 𝓕 (fun t => (tilt A (1/y) t : ℂ)) (x/y) / (√y:ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_div]
      simp only [H, ofReal_div, smul_eq_mul, mul_div_assoc]
    _ = _ := by
      rw [ht, R, model_scale y hy]
      have hn := model_ne (w_pos x)
      have hy' := ofReal_ne_zero.mpr hy.ne'
      have hs := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
      field_simp

private lemma model_int : Integrable (fun x => lap Real.sqrt (w x)) := by
  have hc : Continuous fun x => lap Real.sqrt (w x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (lap_cont sqrt_growth (w_pos x)).comp (by unfold w; fun_prop : ContinuousAt w x)
  have hi : Integrable (fun x : ℝ => (1 + ‖x‖^2) ^ (-(3/2:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  refine (hi.const_mul (√(π/4))).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have he := congrArg norm (model_sq (w_pos x))
  rw [norm_mul, norm_pow, norm_pow, ← ofReal_ofNat, ← ofReal_div,
    Complex.norm_of_nonneg (by positivity)] at he
  have hn : 0 < ‖w x‖ := norm_pos_iff.mpr (by intro h; have := w_re x; simp [h] at this)
  have hw : 1 + ‖x‖ ^ 2 ≤ ‖w x‖^2 := by
    rw [Complex.sq_norm, normSq_apply, w_re, show (w x).im = 2*π*x by simp [w], Real.norm_eq_abs,
      sq_abs, ← sq (2*π*x), mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ (2*π)^2 by nlinarith [Real.pi_gt_three]) (sq_nonneg x)]
  calc
    _ = √(π/4) * (‖w x‖^2) ^ (-(3/2:ℝ)/2) := by
      rw [← Real.rpow_natCast_mul hn.le, show (↑(2:ℕ):ℝ) * (-(3/2:ℝ)/2) = -(3 * (1/2)) by norm_num,
        Real.rpow_neg hn.le, Real.rpow_mul hn.le, Real.rpow_ofNat, ← Real.sqrt_eq_rpow,
        ← he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact (mul_inv_cancel_right₀ (by positivity) _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hw (by norm_num)) (by positivity)

private lemma model_inversion :
    (∫ x, phase x * lap Real.sqrt (w x)) = ↑(Real.exp (-1)) := by
  let g (t : ℝ) := (tilt Real.sqrt 1 t : ℂ)
  have he : 𝓕 g = fun x => lap Real.sqrt (w x) := by
    funext x; simpa only [g, ofReal_one, w] using tilt_ft Real.sqrt 1 x
  have hc : ContinuousAt g 1 := by
    refine ContinuousAt.congr (f := fun t : ℝ => (↑(Real.sqrt t * Real.exp (-(1*t))) : ℂ))
      (by fun_prop) ?_
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
    simp [g, tilt, ht]
  have hi : Integrable g := (tilt_int sqrt_growth zero_lt_one).ofReal
  have h := hi.fourierInv_fourier_eq (he.symm ▸ model_int) hc
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, he] at h
  simpa [phase, smul_eq_mul, g, tilt] using h

-- Pairing with a translated, rescaled test function
private def avg (k : ℝ → ℝ) (y c h : ℝ) :=
  ∫ u, k u * H y (c + h*u)

private def freq (φ : ℝ → ℂ) (y c h x : ℝ) :=
  φ (h*x/y) * phase (c*x/y) * R (w x/y) * lap Real.sqrt (w x)

private lemma affine_ft (g : ℝ → ℂ) (c h t : ℝ) (hh : 0 < h) :
    𝓕 (fun u => g (c + h*u)) t =
      (h:ℂ)⁻¹ * (phase (c*t/h) * 𝓕 g (t/h)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  conv_rhs =>
    rw [← integral_const_mul, ← integral_add_left_eq_self _ c, ← ofReal_inv, ← Complex.real_smul,
      ← abs_of_pos (inv_pos.mpr hh), ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [phase, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  rw [← add_mul, ← ofReal_add]
  congr 2
  field_simp
  ring

private lemma avg_eq {φ : ℝ → ℂ} {k : ℝ → ℝ} (hi : Integrable φ)
    (hk : ∀ u, 𝓕 φ u = k u) {y : ℝ} (hy : 0 < y) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    (avg k y c h : ℂ) = ∫ x, freq φ y c h x := by
  let g (t : ℝ) := (H y t : ℂ)
  let f (u : ℝ) := g (c + h*u)
  have hg : Integrable g := (H_int hy).ofReal
  have hf : Integrable f := (integrable_comp_mul_left_iff _ hh.ne').mpr (hg.comp_add_left c)
  have swap : (∫ x, 𝓕 φ x * f x) = ∫ x, φ x * 𝓕 f x := by
    simpa [smul_eq_mul] using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi hf
  simp_rw [hk, f, g, ← ofReal_mul] at swap
  rw [integral_complex_ofReal] at swap
  have hr : 0 < h/y := div_pos hh hy
  have he := Measure.integral_comp_mul_left (fun x => φ x * 𝓕 f x) (h/y)
  rw [abs_of_pos (inv_pos.mpr hr)] at he
  rw [avg, swap]
  change (∫ x, φ x * 𝓕 f x) = _
  rw [← smul_inv_smul₀ hr.ne' (∫ x, φ x * 𝓕 f x), ← he, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f, freq]
  rw [affine_ft g c h _ hh, show h/y*x/h = x/y by field_simp,
    show c*(h/y*x)/h = c*x/y by field_simp, show h/y*x = h*x/y by ring, Complex.real_smul,
    ofReal_div]
  unfold g
  rw [H_ft x hy]
  have hy' := ofReal_ne_zero.mpr hy.ne'
  have hh' := ofReal_ne_zero.mpr hh.ne'
  field_simp

private lemma freq_bound {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ y : ℝ, 1 ≤ y → ∀ c x : ℝ, ‖freq φ y c h x‖ ≤ g x := by
  let D := Icc (0:ℝ) 1 ×ˢ tsupport φ
  let z (p : ℝ × ℝ) : ℂ := p.1 + ↑(2*π*(p.2/h))*I
  have hz : Continuous z := by unfold z; fun_prop
  have hq : ContinuousOn (fun p => Q (z p)) D := by
    intro p hp
    have he : 0 ≤ (z p).re := by simpa [z] using (show 0 ≤ p.1 from hp.1.1)
    exact ((Q_cont he).comp hz.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hs.isCompact).exists_bound_of_continuousOn hq
  obtain ⟨B,hB⟩ := (hs.isCompact_range hc).exists_bound_of_continuousOn continuousOn_id
  refine ⟨fun x => (|B| * √C) * ‖lap Real.sqrt (w x)‖, model_int.norm.const_mul _, ?_⟩
  intro y hy c x
  have hy' : 0 < y := by linarith
  by_cases he : φ (h*x/y) = 0
  · simp only [freq, he, zero_mul, norm_zero]; positivity
  have hp : (1/y, h*x/y) ∈ D :=
    ⟨⟨by positivity, (div_le_one hy').mpr hy⟩, subset_tsupport φ he⟩
  have hn := hC (1/y, h*x/y) hp
  have ez : z (1/y,h*x/y) = w x/y := by
    simp only [z, w, show h*x/y/h = x/y by field_simp]
    push_cast; ring
  rw [ez, ← R_sq (wy_pos x hy'), norm_pow] at hn
  have hb : ‖φ (h*x/y)‖ ≤ |B| := (hB _ (mem_range_self _)).trans (le_abs_self _)
  simp only [freq, norm_mul, phase, norm_exp_ofReal_mul_I, mul_one]
  gcongr
  exact Real.le_sqrt_of_sq_le hn

private lemma freq_tendsto {K : ℝ} (hk : 0 < K) (hq : Q 0 = (K:ℂ)^2)
    {φ : ℝ → ℂ} (hc : Continuous φ) (d h x : ℝ) :
    Tendsto (fun y => freq φ y (y+d) h x) atTop
      (𝓝 (φ 0 * phase x * K * lap Real.sqrt (w x))) := by
  have ht : Tendsto (fun y : ℝ => w x/y) atTop (𝓝[{z : ℂ | 0 < z.re}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (w x)
    · filter_upwards [eventually_gt_atTop 0] with y hy using wy_pos x hy
  have he : Tendsto (fun y : ℝ => (y+d)*x/y) atTop (𝓝 x) := by
    have H := (tendsto_id.const_div_atTop (d*x)).const_add x
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    dsimp; field_simp
  have hp : Continuous phase := by unfold phase; fun_prop
  exact (((hc.continuousAt.tendsto.comp (tendsto_id.const_div_atTop (h*x))).mul
    (hp.continuousAt.tendsto.comp he)).mul ((R_limit hk hq).comp ht)).mul_const _

private lemma avg_limit {K : ℝ} (hk : 0 < K) (hq : Q 0 = (K:ℂ)^2)
    {φ : ℝ → ℂ} {k : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hi : Integrable k) (he : ∀ u, 𝓕 φ u = k u) (d : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun y => avg k y (y+d) h) atTop (𝓝 ((∫ u, k u) * (K * Real.exp (-1)))) := by
  have hφ := hc.integrable_of_hasCompactSupport hs (μ := volume)
  have h0 : φ 0 = ↑(∫ u, k u) := by
    have hi' : Integrable (𝓕 φ) := by
      rw [show 𝓕 φ = fun u => (k u : ℂ) by ext1; apply he]
      exact hi.ofReal
    rw [← hφ.fourierInv_fourier_eq hi' (hc.continuousAt (x := 0)),
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    simp [he, integral_complex_ofReal]
  obtain ⟨g,hg,hb⟩ := freq_bound hc hs hh
  have ht : Tendsto (fun y => ∫ x, freq φ y (y+d) h x) atTop
      (𝓝 (∫ x, φ 0 * phase x * K * lap Real.sqrt (w x))) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg
      (ae_of_all _ (freq_tendsto hk hq hc d h))
    · filter_upwards [eventually_gt_atTop 0] with y hy
      have hr : Continuous (fun x => R (w x/y)) := continuous_iff_continuousAt.mpr fun x =>
        (R_cont (wy_pos x hy)).comp (f := fun x => w x/y) (by unfold w; fun_prop)
      have hl : Continuous (fun x => lap Real.sqrt (w x)) := continuous_iff_continuousAt.mpr fun x =>
        (lap_cont sqrt_growth (w_pos x)).comp (by unfold w; fun_prop : ContinuousAt w x)
      exact (((hc.comp (show Continuous (fun x => h*x/y) by fun_prop)).mul
        (show Continuous (fun x => phase ((y+d)*x/y)) by unfold phase; fun_prop)).mul hr
        |>.mul hl).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with y hy using ae_of_all _ (hb y hy (y+d))
  have e : (∫ x, φ 0 * phase x * K * lap Real.sqrt (w x)) =
      ↑((∫ u, k u) * (K * Real.exp (-1))) := by
    rw [ofReal_mul, ofReal_mul, ← h0, ← model_inversion, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e] at ht
  refine (continuous_re.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact congrArg re (avg_eq hφ he hy (y+d) hh).symm

-- Monotonicity removes the smoothing.
private lemma H_nonneg (y t : ℝ) : 0 ≤ H y t := by
  unfold H tilt
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    exact div_nonneg (mul_nonneg (mul_nonneg ht.le (a_nonneg _)) (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)
  · simp [ht]

private lemma H_slow {y s t δ : ℝ} (hy : 1 ≤ y) (hst : s ≤ t) (hd : t ≤ s + 2*δ) :
    H y s * Real.exp (-4*δ) ≤ H y t := by
  by_cases hs : 0 < s
  · have ht := hs.trans_le hst
    have eq (u : ℝ) (hu : 0 < u) :
        H y u = u * B (Real.exp u) * Real.exp (-u - (1/y)*u) / √y := by
      rw [H, tilt, indicator_of_mem (mem_Ioi.mpr hu), A, a, sub_eq_add_neg, Real.exp_add]
      ring
    rw [eq s hs, eq t ht, div_mul_eq_mul_div, mul_assoc _ (Real.exp _), ← Real.exp_add]
    have he : -s - (1/y)*s + -4*δ ≤ -t - (1/y)*t := by
      have hn : 1/y ≤ 1 := (div_le_one (by linarith : 0 < y)).mpr hy
      nlinarith [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hst)]
    have hn : 0 ≤ B (Real.exp s) := (sum_bound _).1
    have hm := B_mono (Real.exp_le_exp.mpr hst)
    have hn' := hn.trans hm
    gcongr
  · simpa [H, tilt, hs] using H_nonneg y t

private def mass (k : ℝ → ℝ) (T : ℝ) := ∫ u in Ioc (-T) T, k u

private lemma mass_limit {k : ℝ → ℝ} (hi : Integrable k) :
    Tendsto (mass k) atTop (𝓝 (∫ u, k u)) := by
  refine (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact intervalIntegral.integral_of_le (by linarith : -T ≤ T)

private lemma avg_int {φ : ℝ → ℂ} {k : ℝ → ℝ} (hi : Integrable φ)
    (he : ∀ u, 𝓕 φ u = k u) {y : ℝ} (hy : 1 ≤ y) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun u => k u * H y (c + h*u)) := by
  have hg : Integrable (fun u => H y (c + h*u)) :=
    (integrable_comp_mul_left_iff _ hh.ne').mpr ((H_int (zero_lt_one.trans_le hy)).comp_add_left c)
  have hc : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner hi
  have hk : Continuous k := by
    convert! continuous_re.comp hc using 1
    ext u
    simp [he]
  refine hg.bdd_mul (c := ∫ x, ‖φ x‖) hk.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [← norm_real, ← he, Real.fourier_real_eq_integral_exp_smul]
  exact norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun v => by
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul])

private lemma avg_right {k : ℝ → ℝ} (hi : Integrable k) (hn : ∀ u, 0 ≤ k u)
    {y s δ T : ℝ} (hy : 1 ≤ y) (hd : 0 < δ) (ht : 0 < T)
    (ha : Integrable (fun u => k u * H y (s+δ + δ/T*u))) :
    mass k T * (H y s * Real.exp (-4*δ)) ≤ avg k y (s+δ) (δ/T) := by
  rw [avg, ← integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc ha,
    mass, ← integral_mul_const]
  refine le_add_of_le_of_nonneg ?_ (setIntegral_nonneg measurableSet_Ioc.compl fun u _ =>
    mul_nonneg (hn u) (H_nonneg _ _))
  refine setIntegral_mono_on (hi.mul_const _).integrableOn ha.integrableOn
    measurableSet_Ioc fun u hu => mul_le_mul_of_nonneg_left (H_slow hy ?_ ?_) (hn u)
  · have h := mul_le_mul_of_nonneg_left hu.1.le (div_pos hd ht).le
    rw [mul_neg, div_mul_cancel₀ _ ht.ne'] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left hu.2 (div_pos hd ht).le
    rw [div_mul_cancel₀ _ ht.ne'] at h
    linarith

private lemma avg_left {k : ℝ → ℝ} (hi : Integrable k) (hn : ∀ u, 0 ≤ k u)
    {y s δ T C : ℝ} (hy : 1 ≤ y) (hd : 0 < δ) (ht : 0 < T) (hb : ∀ t, H y t ≤ C)
    (ha : Integrable (fun u => k u * H y (s + -δ + δ/T*u))) :
    avg k y (s + -δ) (δ/T) * Real.exp (-4*δ) ≤
      mass k T * H y s + ((∫ u, k u) - mass k T) * C := by
  have htail : (∫ u, k u) - mass k T = ∫ u in (Ioc (-T) T)ᶜ, k u := by
    rw [← integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hi, mass, add_sub_cancel_left]
  rw [avg, ← integral_mul_const, ← integral_add_compl (s := Ioc (-T) T)
    measurableSet_Ioc (ha.mul_const _), htail, mass, ← integral_mul_const, ← integral_mul_const]
  apply add_le_add
  · refine setIntegral_mono_on (ha.mul_const _).integrableOn (hi.mul_const _).integrableOn
      measurableSet_Ioc fun u hu => ?_
    have h := mul_le_mul_of_nonneg_left hu.1.le (div_pos hd ht).le
    have h' := mul_le_mul_of_nonneg_left hu.2 (div_pos hd ht).le
    rw [mul_neg, div_mul_cancel₀ _ ht.ne'] at h
    rw [div_mul_cancel₀ _ ht.ne'] at h'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H_slow hy (by linarith) (by linarith)) (hn u)
  · refine setIntegral_mono_on (ha.mul_const _).integrableOn (hi.mul_const _).integrableOn
      measurableSet_Ioc.compl fun u _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (H_nonneg _ _)
      (Real.exp_le_one_iff.mpr (by linarith))).trans (hb _)) (hn u)

private lemma H_bound {φ : ℝ → ℂ} {k : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hi : Integrable k) (hn : ∀ u, 0 ≤ k u) (hp : 0 < ∫ u, k u) (he : ∀ u, 𝓕 φ u = k u) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ∀ t, H y t ≤ C := by
  obtain ⟨T,hT,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((mass_limit hi).eventually_const_lt hp)).exists
  have hh := div_pos hT hT
  obtain ⟨g,hg,hb⟩ := freq_bound hc hs hh
  have hφ := hc.integrable_of_hasCompactSupport hs (μ := volume)
  refine ⟨(∫ x, g x) / (mass k T * Real.exp (-4*T)), fun y hy t => ?_⟩
  rw [le_div_iff₀ (mul_pos hm (Real.exp_pos _)), mul_left_comm]
  refine (avg_right hi hn hy hT hT (avg_int hφ he hy (t+T) hh)).trans ?_
  refine (Real.le_norm_self _).trans ?_
  rw [← norm_real, avg_eq hφ he (zero_lt_one.trans_le hy) _ hh]
  exact norm_integral_le_of_norm_le hg (ae_of_all _ (hb y hy (t+T)))

private lemma diagonal {K : ℝ} (hk : 0 < K) (hq : Q 0 = (K:ℂ)^2) :
    Tendsto (fun y => H y y) atTop (𝓝 (K * Real.exp (-1))) := by
  obtain ⟨φ,k,hc,hs,hi,hn,hp,he⟩ := kernel
  obtain ⟨C,hC⟩ := H_bound hc hs hi hn hp he
  have hφ := hc.integrable_of_hasCompactSupport hs (μ := volume)
  let M := ∫ u, k u
  let L := K * Real.exp (-1)
  have hm : Tendsto (mass k) atTop (𝓝 M) := mass_limit hi
  have ht : Tendsto (fun T : ℝ => Real.exp (-4*(1/T))) atTop (𝓝 1) := by
    simpa using ((tendsto_id.const_div_atTop (1:ℝ)).const_mul (-4)).rexp
  have good := (eventually_gt_atTop (0:ℝ)).and (hm.eventually_const_lt hp)
  rw [tendsto_order]
  constructor
  · intro v hv
    have hl : Tendsto (fun T => mass k T * v + (M - mass k T) * C) atTop (𝓝 (M*v)) := by
      have hM : Tendsto (fun _ : ℝ => M) atTop (𝓝 M) := tendsto_const_nhds
      simpa using (hm.mul_const v).add ((hM.sub hm).mul_const C)
    have hr : Tendsto (fun T => M*L*Real.exp (-4*(1/T))) atTop (𝓝 (M*L)) := by
      simpa using ht.const_mul (M*L)
    obtain ⟨T,⟨hT,hM⟩,hV⟩ := (good.and (hl.eventually_lt hr
      (mul_lt_mul_of_pos_left hv hp))).exists
    have hd := one_div_pos.mpr hT
    have hh := div_pos hd hT
    have ha := (avg_limit hk hq hc hs hi he (-(1/T)) hh).mul_const (Real.exp (-4*(1/T)))
    filter_upwards [eventually_ge_atTop 1, ha.eventually_const_lt hV] with y hy h
    have h' := avg_left hi hn hy hd hT (hC y hy) (avg_int hφ he hy (y + -(1/T)) hh)
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right (h.trans_le h')) hM.le
  · intro v hv
    have hl : Tendsto (fun T => mass k T * (v * Real.exp (-4*(1/T)))) atTop (𝓝 (M*v)) := by
      simpa using hm.mul (ht.const_mul v)
    obtain ⟨T,⟨hT,hM⟩,hV⟩ := (good.and (hl.eventually_const_lt
      (mul_lt_mul_of_pos_left hv hp))).exists
    have hd := one_div_pos.mpr hT
    have hh := div_pos hd hT
    have ha := avg_limit hk hq hc hs hi he (1/T) hh
    filter_upwards [eventually_ge_atTop 1, ha.eventually_lt_const hV] with y hy h
    have h' := avg_right hi hn hy hd hT (avg_int hφ he hy (y+1/T) hh)
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left (h'.trans_lt h) hM.le)
      (Real.exp_pos _).le

private lemma landau {K : ℝ} (hk : 0 < K) (hq : Q 0 = (K:ℂ)^2) :
    Tendsto (fun x : ℝ => (ch23SumTwoSqCount x : ℝ) * √(Real.log x) / x) atTop (𝓝 K) := by
  have ht := ((diagonal hk hq).comp Real.tendsto_log_atTop).div_const (Real.exp (-1))
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  simp only [Function.comp_apply, H, tilt, indicator_of_mem (mem_Ioi.mpr hl),
    A, a, Real.exp_log hx', Real.exp_neg, one_div, inv_mul_cancel₀ hl.ne', count_eq hx'.le]
  have hs := Real.sqrt_pos.mpr hl
  have he := Real.exp_pos 1
  field_simp
  rw [Real.sq_sqrt hl.le, mul_comm]

end Landau

open Landau

theorem solution(P : ℝ)
    (hP : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) % 4 = 3 then (1 - (((p : ℕ) : ℝ) ^ 2)⁻¹)⁻¹ else 1) P) :
    Filter.Tendsto
      (fun x : ℝ => (ch23SumTwoSqCount x : ℝ) * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (Real.sqrt (P / 2))) := by
  have h₂ : 1 < (2:ℂ).re := by norm_num
  have hj : LSeries j 2 = (P:ℂ) := by
    apply (prod_j h₂).unique
    refine (hP.map ofRealHom continuous_ofReal).congr_fun fun p => ?_
    simp only [Function.comp_apply, ofRealHom_eq_coe, cpow_neg]
    split <;> simp
  have hP0 : 0 ≤ P := by
    refine HasProd.nonneg (fun p => ?_) hP
    split
    · have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
        ((one_lt_sq_iff₀ (by positivity : 0 ≤ (p.val:ℝ))).mpr hp)).le)
    · exact zero_le_one
  have hp : 0 < P := hP0.lt_of_ne (by
    intro e
    exact j_ne h₂ (by rw [hj, ← e, ofReal_zero]))
  refine landau (Real.sqrt_pos.mpr (by positivity)) ?_
  have hg : G 0 = (P:ℂ)/2 * π := by
    simp only [G, add_zero, Z, Function.update_self, chi_one, mul_one, hj, cpow_neg,
      cpow_one, one_pow]
    ring
  have hn := (G_regular (z := 0) le_rfl).2
  have hπ := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Q, zero_mul, sub_zero, ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_div, ofReal_ofNat,
    div_eq_iff (mul_ne_zero hn hπ), hg]
  ring