-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_ge3_n34_pf
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:38.678045+00:00
-- url     : https://prove2.me/submissions/4af4c003-0bfb-43bf-9671-cd5e8e346d5d

import Mathlib

open Finset Real Set
noncomputable section

private def lam (x : ℝ) := x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x))
private def major (x : ℝ) := 1 - x - x ^ 4 / 12 - x ^ 5 / 20

private lemma major_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 11 / 13) :
    exp (-lam x) ≤ major x := by
  let F (t : ℝ) := major t * exp (lam t)
  have der (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (11 / 13)) :
      HasDerivAt F (exp (lam t) * t ^ 5 * ((1 - t) / 5 - t ^ 2 / 36 - t ^ 3 / 60) /
        (1 - t) ^ 2) t := by
    have h : 0 < 1 - t := by linarith [ht.2]
    have idt := hasDerivAt_id' t
    have d := (idt.const_sub 1)
    have l := (idt.add ((idt.pow 2).div_const 2)).add
      ((idt.pow 3).div (d.const_mul 3) (by dsimp; positivity))
    have m := (d.sub ((idt.pow 4).div_const 12)).sub ((idt.pow 5).div_const 20)
    convert m.mul l.exp using 1 <;> try rfl
    simp only [lam, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  have mono : MonotoneOn F (Icc (0 : ℝ) (11 / 13)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht0, ht1⟩ := (show t ∈ Icc (0 : ℝ) (11 / 13) from interior_subset ht)
    rw [(der t ⟨ht0, ht1⟩).deriv]
    have h : 0 ≤ (1 - t) / 5 - t ^ 2 / 36 - t ^ 3 / 60 := by
      linarith [pow_le_pow_left₀ ht0 ht1 2, pow_le_pow_left₀ ht0 ht1 3]
    positivity
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mono ⟨le_rfl, by norm_num⟩ ⟨hx, hx'⟩ hx
  simpa [F, major, lam, mul_comm] using h

private def tiny (v : ℝ) := lam (v * (1 / 1060000))
private def wt (v : ℝ) := v * (1 / 1060000) * exp (tiny v)
private def lin (v : ℝ) := 241 / 106 * (1000002 / 1000000) * v
private def quad (v : ℝ) := 1 + lin v + lin v ^ 2 / 2
private def upper (y q v : ℝ) := exp (-(v * (241 / 106))) * (1000002 / 1000000) *
    (y * quad v + q * v * (1 + lin v))

private def tail (d h q v : ℝ) :=
  let L := lam (v * h)
  let W := v * q * exp L
  exp (-(L + d * tiny v)) *
    (1 + (W + d * wt v) + ((W + d * wt v) ^ 2 - (W ^ 2 + d * wt v ^ 2)) / 2)

private lemma tiny_bounds {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    v * (1 / 1060000) ≤ tiny v ∧ exp (tiny v) ≤ 1000002 / 1000000 := by
  let x := v * (1 / 1060000)
  have lo : 0 ≤ x := mul_nonneg hv.1 (by norm_num)
  have hi : x ≤ 1 / 1060000 := by dsimp [x]; linarith [hv.2]
  have den : 0 < 3 * (1 - x) := by linarith
  have h : x ≤ lam x := by unfold lam; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h' : lam x ≤ 1 / 1000000 := by
    have t : x ^ 3 / (3 * (1 - x)) ≤ 1 / 1000000000000 := by
      rw [div_le_iff₀ den]
      linarith [pow_le_pow_left₀ lo hi 3]
    unfold lam
    linarith [pow_le_pow_left₀ lo hi 2]
  refine ⟨h, (Real.exp_le_exp.mpr h').trans ?_⟩
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

private lemma tail_bound (d h q v y : ℝ) (hd : 2409999 ≤ d) (hd' : d ≤ 2410000)
    (hq : 0 ≤ q) (hv : v ∈ Icc (0 : ℝ) 1) (hy : exp (-lam (v * h)) ≤ y) :
    tail d h q v ≤ upper y q v := by
  have hv0 := hv.1
  have hd0 : 0 ≤ d := by linarith
  have hw0 : 0 ≤ wt v := by unfold wt; positivity
  obtain ⟨hl, he⟩ := tiny_bounds hv
  have hw : d * wt v ≤ lin v := by
    calc
      _ ≤ 2410000 * (v * (1 / 1060000) * (1000002 / 1000000)) := by unfold wt; gcongr
      _ = _ := by unfold lin; ring
  have hb : exp (-(d * tiny v)) ≤ exp (-(v * (241 / 106))) * (1000002 / 1000000) := by
    have h' := mul_le_mul hd hl (by positivity) hd0
    calc
      _ ≤ exp (-(v * (241 / 106)) + tiny v) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by rw [Real.exp_add]; gcongr
  let L := lam (v * h)
  let W := v * q * exp L
  have cancel : exp (-L) * W = q * v := by
    dsimp [W]; rw [Real.exp_neg]; field_simp
  have hq' : 1 + d * wt v + ((d * wt v) ^ 2 - d * wt v ^ 2) / 2 ≤ quad v := by
    unfold quad
    linarith [pow_le_pow_left₀ (mul_nonneg hd0 hw0) hw 2, mul_nonneg hd0 (sq_nonneg (wt v))]
  have hlin : 0 ≤ lin v := by unfold lin; positivity
  have hquad : 0 ≤ quad v := by unfold quad; positivity
  have hy0 := (Real.exp_pos _).le.trans hy
  calc
    tail d h q v = exp (-(d * tiny v)) *
        (exp (-L) * (1 + d * wt v + ((d * wt v) ^ 2 - d * wt v ^ 2) / 2) +
          q * v * (1 + d * wt v)) := by
      change exp (-(L + d * tiny v)) * (1 + (W + d * wt v) + ((W + d * wt v) ^ 2 - (W ^ 2 + d * wt v ^ 2)) / 2) = _
      rw [neg_add, Real.exp_add, ← cancel]
      ring
    _ ≤ exp (-(d * tiny v)) * (exp (-L) * quad v + q * v * (1 + lin v)) := by gcongr
    _ ≤ upper y q v := by unfold upper; gcongr

private def psi (v : ℝ) := exp (-(v * (170 / 53))) * (1 + 3 * v + (3 * v) ^ 2 / 2 + (3 * v) ^ 3 / 6)
private def phi (v : ℝ) := exp (-(v * (170 / 53))) * (1 + 3 * v + (3 * v) ^ 2 / 2)
private def base (v : ℝ) := -(5677 / 1378) * psi v + (273279759 / 112360000) * (v * psi v)
    - (269319759 / 112360000) * (v * phi v)
private def extra (v : ℝ) := 77 / 117 * upper 1 0 v +
    241 / 106 * upper (major (v * (11 / 13))) (77 / 117) v

private lemma expK : exp (-(170 / 53 : ℝ)) ≤ 40456 / 1000000 := by
  have h := (abs_le.mp (Real.exp_bound (x := -(170 / 53) / 4) (by norm_num)
    (n := 10) (by norm_num))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show -(170 / 53 : ℝ) = (↑(4 : ℕ) : ℝ) * (-(170 / 53) / 4) by norm_num, Real.exp_nat_mul]
  have h' : exp (-(170 / 53) / 4) ≤ 4484825 / 10000000 := by linarith
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h' 4).trans (by norm_num)

private lemma expU : exp (-(241 / 106 : ℝ)) ≤ 102944 / 1000000 := by
  have h := (abs_le.mp (Real.exp_bound (x := -(241 / 106) / 4) (by norm_num)
    (n := 10) (by norm_num))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show -(241 / 106 : ℝ) = (↑(4 : ℕ) : ℝ) * (-(241 / 106) / 4) by norm_num, Real.exp_nat_mul]
  have h' : exp (-(241 / 106) / 4) ≤ 566435 / 1000000 := by linarith
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h' 4).trans (by norm_num)

private def B (v : ℝ) := exp (-(v * (170 / 53))) * (
    71388390529444307 / 18458141000000000 + 3667765744572639 / 442661300000000 * v +
    482467164046119 / 67701140000000 * v ^ 2 + 587440764441 / 398242000000 * v ^ 3 -
    2459517831 / 720800000 * v ^ 4)

private def G (v : ℝ) := exp (-(v * (241 / 106))) * (
    -(4340841816127325388920069734438907 / 8707427955479160375000000000000000) +
    6887090453972786630380180265561093 / 3829823084152659750000000000000000 * v +
    5798302021906285265589156288687031 / 1122991001162329000000000000000000 * v ^ 2 +
    28493293646330541892023043990711 / 4659713697769000000000000000000 * v ^ 3 +
    7683610061066606374603907 / 3441600500000000000000000 * v ^ 4 +
    7536589725359856374603907 / 7568665000000000000000000 * v ^ 5 +
    6931593436752287359718846877 / 20859240740000000000000000000 * v ^ 6 +
    1169257406891379264050503131 / 20859240740000000000000000000 * v ^ 7)

set_option maxHeartbeats 1200000 in
private lemma base_deriv (v : ℝ) : HasDerivAt B (base v) v := by
  have d := hasDerivAt_id' v
  have h := ((d.const_mul (3667765744572639 / 442661300000000)).const_add
    (71388390529444307 / 18458141000000000))
  have h := h.add ((d.pow 2).const_mul (482467164046119 / 67701140000000))
  have h := h.add ((d.pow 3).const_mul (587440764441 / 398242000000))
  have h := h.sub ((d.pow 4).const_mul (2459517831 / 720800000))
  convert ((d.mul_const (170 / 53)).neg.exp).mul h using 1 <;> try rfl
  simp only [base, psi, phi, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  ring

set_option maxHeartbeats 2000000 in
private lemma extra_deriv (v : ℝ) : HasDerivAt G (extra v) v := by
  have d := hasDerivAt_id' v
  have h := ((d.const_mul (6887090453972786630380180265561093 / 3829823084152659750000000000000000)).const_add
    (-(4340841816127325388920069734438907 / 8707427955479160375000000000000000)))
  have h := h.add ((d.pow 2).const_mul (5798302021906285265589156288687031 / 1122991001162329000000000000000000))
  have h := h.add ((d.pow 3).const_mul (28493293646330541892023043990711 / 4659713697769000000000000000000))
  have h := h.add ((d.pow 4).const_mul (7683610061066606374603907 / 3441600500000000000000000))
  have h := h.add ((d.pow 5).const_mul (7536589725359856374603907 / 7568665000000000000000000))
  have h := h.add ((d.pow 6).const_mul (6931593436752287359718846877 / 20859240740000000000000000000))
  have h := h.add ((d.pow 7).const_mul (1169257406891379264050503131 / 20859240740000000000000000000))
  convert ((d.mul_const (241 / 106)).neg.exp).mul h using 1 <;> try rfl
  simp only [extra, upper, major, quad, lin, Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
  ring

private lemma certificate :
    1 + (∫ v in (0 : ℝ)..1, base v) + (∫ v in (0 : ℝ)..1, extra v) < 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => base_deriv x)
      (Continuous.intervalIntegrable (by unfold base psi phi; fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => extra_deriv x)
      (Continuous.intervalIntegrable (by unfold extra upper major quad lin; fun_prop) _ _)]
  norm_num [B, G]
  linarith only [expK, expU]

@[irreducible] private def population : ℕ := 2410000
private lemma pop_card : (↑population : ℝ) = 2410000 := by unfold population; norm_num
private abbrev Edge := Option (Fin population)
private def size : Edge → ℝ
  | none => 11 / 13
  | some _ => 1 / 1060000
private def prob : Edge → ℝ
  | none => 2 / 9
  | some _ => 0

private def failTerm (f : Edge) (v : ℝ) :=
  let L (g : Edge) := lam (v * size g)
  let W (g : Edge) := v * (1 - prob g) * size g * exp (L g)
  exp (-∑ g ∈ Finset.univ.erase f, L g) *
    (1 + ∑ g ∈ Finset.univ.erase f, W g +
      ((∑ g ∈ Finset.univ.erase f, W g) ^ 2 - ∑ g ∈ Finset.univ.erase f, (W g) ^ 2) / 2)

private lemma failure_none : failTerm none = tail 2410000 0 0 := by
  funext v
  simp only [failTerm, sum_erase_eq_sub (mem_univ (none : Edge)), Fintype.sum_option, size, prob,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card,
    tail, wt, tiny, mul_zero, zero_mul, sub_zero, mul_one, show lam 0 = 0 by norm_num [lam]]
  ring

private lemma failure_some (i : Fin population) :
    failTerm (some i) = tail 2409999 (11 / 13) (77 / 117) := by
  funext v
  simp only [failTerm, sum_erase_eq_sub (mem_univ (some i)), Fintype.sum_option, size, prob,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card,
    tail, wt, tiny, sub_zero, mul_one]
  ring

private lemma tail_integrable (d h q : ℝ) (hh : h ≤ 11 / 13) :
    IntervalIntegrable (tail d h q) MeasureTheory.volume 0 1 := by
  have hc (a : ℝ) (ha : a ≤ 11 / 13) :
      ContinuousOn (fun v => lam (v * a)) (Icc (0 : ℝ) 1) := by
    unfold lam
    have den (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : 3 * (1 - v * a) ≠ 0 := by
      have := mul_le_mul_of_nonneg_left ha hv.1
      linarith [hv.2]
    fun_prop (disch := exact den)
  have h₁ := hc h hh
  have h₂ : ContinuousOn tiny (Icc (0 : ℝ) 1) := hc _ (by norm_num : (1 : ℝ) / 1060000 ≤ 11 / 13)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  unfold tail wt
  dsimp only
  fun_prop

private lemma fail_bound :
    (∑ f : Edge, (1 - prob f) * size f * ∫ v in (0 : ℝ)..1, failTerm f v)
      ≤ ∫ v in (0 : ℝ)..1, extra v := by
  have h0 := tail_integrable 2410000 0 0 (by norm_num)
  have h1 := tail_integrable 2409999 (11 / 13) (77 / 117) le_rfl
  have hle :
      (∫ v in (0 : ℝ)..1, 77 / 117 * tail 2410000 0 0 v +
        241 / 106 * tail 2409999 (11 / 13) (77 / 117) v)
        ≤ ∫ v in (0 : ℝ)..1, extra v := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((h0.const_mul _).add (h1.const_mul _))
      (Continuous.intervalIntegrable (by unfold extra upper major quad lin; fun_prop) _ _) ?_
    intro v hv
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact tail_bound _ _ _ v 1 (by norm_num) le_rfl le_rfl hv (by norm_num [lam])
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact tail_bound _ _ _ v _ le_rfl (by norm_num) (by norm_num) hv
        (major_bound (mul_nonneg hv.1 (by norm_num)) (by linarith [hv.2]))
  rw [intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  simp only [Fintype.sum_option, prob, size, failure_none, failure_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]
  linarith only [hle]

private lemma base_identity :
    (∫ v in (0 : ℝ)..1, base v) =
      -(5677 / 1378) * (∫ v in (0 : ℝ)..1, psi v) +
        273279759 / 112360000 * (∫ v in (0 : ℝ)..1, v * psi v) -
        269319759 / 112360000 * (∫ v in (0 : ℝ)..1, v * phi v) := by
  have h := Continuous.intervalIntegrable (μ := MeasureTheory.volume)
    (show Continuous psi by unfold psi; fun_prop) 0 1
  have h' := Continuous.intervalIntegrable (μ := MeasureTheory.volume)
    (show Continuous (fun v => v * psi v) by unfold psi; fun_prop) 0 1
  have h'' := Continuous.intervalIntegrable (μ := MeasureTheory.volume)
    (show Continuous (fun v => v * phi v) by unfold phi; fun_prop) 0 1
  unfold base
  rw [intervalIntegral.integral_sub ((h.const_mul _).add (h'.const_mul _)) (h''.const_mul _),
    intervalIntegral.integral_add (h.const_mul _) (h'.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1600000 in
theorem solution : ¬ ∀ {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 3 ≤ n) (hn4 : n ≤ 4) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1),
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            Real.exp (-∑ g ∈ D.erase f, (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) *
              (1 + ∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))
                + (if n = 4 then ((∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2
                    - ∑ g ∈ D.erase f, (v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2) / 2 else 0)) := by
  intro valid
  have hp : ∀ f ∈ (Finset.univ : Finset Edge), 0 ≤ prob f ∧ prob f ≤ 1 := by
    intro f _; cases f <;> norm_num [prob]
  have ha : ∀ f ∈ (Finset.univ : Finset Edge), 0 ≤ size f ∧ size f ≤ exp (-(prob f / 2)) := by
    intro f _
    refine ⟨by cases f <;> norm_num [size], le_trans ?_ (Real.add_one_le_exp _)⟩
    cases f <;> norm_num [size, prob]
  have h := valid Finset.univ size prob 4 (by decide) le_rfl hp ha 3 1 (170 / 53) 3
    (by simp only [Fintype.sum_option, size, prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num) (by norm_num)
    (by simp only [Fintype.sum_option, size, prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num) (by norm_num)
    (by simp only [Fintype.sum_option, size, prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num)
  have hs : (1 + ∑ f : Edge, size f) = 5677 / 1378 := by
    simp only [Fintype.sum_option, size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num
  have hd : (∑ f : Edge, size f * (1 - size f) / (1 - prob f * size f / 2) ^ 2) =
      273279759 / 112360000 := by
    simp only [Fintype.sum_option, size, prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num
  have hr : (∑ f : Edge, (1 - prob f) * (size f * (1 - size f) / (1 - prob f * size f / 2) ^ 2)) =
      269319759 / 112360000 := by
    simp only [Fintype.sum_option, size, prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pop_card]; norm_num
  have h4 (v : ℝ) : exp (-(v * (170 / 53))) *
      (∑ i ∈ Finset.range 4, (v * 3) ^ i / (i.factorial : ℝ)) = psi v := by
    norm_num [psi, Finset.sum_range_succ, Nat.factorial]; ring
  have h3 (v : ℝ) : exp (-(v * (170 / 53))) *
      (∑ i ∈ Finset.range (4 - 1), (v * 3) ^ i / (i.factorial : ℝ)) = phi v := by
    norm_num [phi, Finset.sum_range_succ, Nat.factorial]; ring
  have hv4 (v : ℝ) : v * exp (-(v * (170 / 53))) *
      (∑ i ∈ Finset.range 4, (v * 3) ^ i / (i.factorial : ℝ)) = v * psi v := by
    rw [mul_assoc, h4]
  have hv3 (v : ℝ) : v * exp (-(v * (170 / 53))) *
      (∑ i ∈ Finset.range (4 - 1), (v * 3) ^ i / (i.factorial : ℝ)) = v * phi v := by
    rw [mul_assoc, h3]
  rw [hs, hd, hr] at h
  simp only [h4, hv4, hv3, one_mul, if_true] at h
  change 0 ≤ 1 - 5677 / 1378 * (∫ v in (0 : ℝ)..1, psi v) +
      273279759 / 112360000 * (∫ v in (0 : ℝ)..1, v * psi v) -
      269319759 / 112360000 * (∫ v in (0 : ℝ)..1, v * phi v) +
      (∑ f : Edge, (1 - prob f) * size f * ∫ v in (0 : ℝ)..1, failTerm f v) at h
  linarith only [h, certificate, base_identity, fail_bound]
