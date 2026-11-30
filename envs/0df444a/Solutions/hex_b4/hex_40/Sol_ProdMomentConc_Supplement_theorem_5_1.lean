-- Prove2me | solution 1 for ProdMomentConc.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:06:18.064741+00:00
-- url     : https://prove2.me/submissions/ccf39465-263d-4d72-9ab3-335415cc17b8

import Mathlib
import Definitions.hex_74.hex_52.Def_FiniteTD_Markov_Chain
import Definitions.hex_ae.hex_77.Def_ProdMomentConc_Supplement_SpectralNorm


section -- MarkovGap


open scoped BigOperators Matrix

namespace ProdMomentConc.Supplement

open FiniteTD.Markov

variable {n : ℕ}

theorem stationary_pos_of_ergodic {M : Fin n → Fin n → ℝ} (hErg : IsErgodic M)
    {π : Fin n → ℝ} (hπ : IsStationaryDist M π) (y : Fin n) : 0 < π y := by
  obtain ⟨N, hN⟩ := hErg
  have hstationary : π ᵥ* Matrix.of M = π := funext hπ.2.2
  have hpow : ∀ d : ℕ, π ᵥ* (Matrix.of M ^ d) = π := by
    intro d
    induction d with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ d ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstationary]
  have hsome : ∃ z, 0 < π z := by
    by_contra! h
    have hsum : (∑ x, π x) ≤ 0 := Finset.sum_nonpos fun x _ => h x
    rw [hπ.2.1] at hsum
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hsum
  obtain ⟨z, hz⟩ := hsome
  calc
    0 < π z * (Matrix.of M ^ N) z y := mul_pos hz (hN z y)
    _ ≤ ∑ x, π x * (Matrix.of M ^ N) x y :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hπ.1 x) (hN x y).le) (Finset.mem_univ z)
    _ = π y := congrFun (hpow N) y

private theorem piInner_sq_nonneg {π : Fin n → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (v : Fin n → ℝ) : 0 ≤ piInner π v v := by
  unfold piInner
  apply Finset.sum_nonneg
  intro x _
  calc
    0 ≤ π x * (v x)^2 := mul_nonneg (hπ x) (sq_nonneg _)
    _ = π x * v x * v x := by ring

private theorem piNorm_pos_of_ne_zero {π : Fin n → ℝ}
    (hπ : ∀ x, 0 < π x) {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < piNorm π v := by
  have hsome : ∃ x, v x ≠ 0 := by
    by_contra! h
    apply hv
    exact funext h
  obtain ⟨x, hx⟩ := hsome
  apply Real.sqrt_pos.2
  calc
    0 < π x * v x * v x := by
      rw [mul_assoc, ← sq]
      exact mul_pos (hπ x) (sq_pos_of_ne_zero hx)
    _ ≤ piInner π v v :=
      Finset.single_le_sum (f := fun y => π y * v y * v y)
        (fun y _ => by
          rw [mul_assoc, ← sq]
          exact mul_nonneg (hπ y).le (sq_nonneg _))
        (Finset.mem_univ x)

theorem piMean_applyM_eq {M : Fin n → Fin n → ℝ} {π : Fin n → ℝ}
    (hπ : IsStationaryDist M π) (v : Fin n → ℝ) :
    piMean π (applyM M v) = piMean π v := by
  unfold piMean applyM
  calc
    (∑ x, π x * ∑ y, M x y * v y) =
        ∑ x, ∑ y, (π x * M x y) * v y := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ y, ∑ x, (π x * M x y) * v y := Finset.sum_comm
    _ = ∑ y, π y * v y := by
      simp_rw [← Finset.sum_mul, hπ.2.2]

theorem piNorm_applyM_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    {π : Fin n → ℝ} (hπ : IsStationaryDist M π) (v : Fin n → ℝ) :
    piNorm π (applyM M v) ≤ piNorm π v := by
  have hrow (x : Fin n) : (applyM M v x)^2 ≤ ∑ y, M x y * (v y)^2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y => M x y * v y) (f := M x) (g := fun y => M x y * (v y)^2)
      (fun y _ => hM.1 x y) (fun y _ => mul_nonneg (hM.1 x y) (sq_nonneg _))
      (fun y _ => by ring_nf; rfl)
    simpa only [hM.2 x, one_mul, applyM] using h
  apply Real.sqrt_le_sqrt
  calc
    piInner π (applyM M v) (applyM M v) = ∑ x, π x * (applyM M v x)^2 := by
      simp only [piInner, pow_two, mul_assoc]
    _ ≤ ∑ x, π x * ∑ y, M x y * (v y)^2 :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hπ.1 x))
    _ = piMean π (applyM M (fun y => (v y)^2)) := rfl
    _ = piInner π v v := by
      rw [piMean_applyM_eq hπ]
      simp only [piMean, piInner, pow_two, mul_assoc]

private theorem specNorm_facts {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    {π : Fin n → ℝ} (hπ : IsStationaryDist M π) (hpos : ∀ x, 0 < π x) :
    0 ≤ specNorm M π ∧ specNorm M π ≤ 1 ∧
      ∀ v, piMean π v = 0 → piNorm π (applyM M v) ≤ specNorm M π * piNorm π v := by
  let rates := {c : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ piMean π v = 0 ∧
    c = piNorm π (applyM M v) / piNorm π v}
  change 0 ≤ sSup rates ∧ sSup rates ≤ 1 ∧
    ∀ v, piMean π v = 0 → piNorm π (applyM M v) ≤ sSup rates * piNorm π v
  have hupper : (1 : ℝ) ∈ upperBounds rates := by
    rintro _ ⟨v, hv, _, rfl⟩
    exact (div_le_one (piNorm_pos_of_ne_zero hpos hv)).mpr (piNorm_applyM_le hM hπ v)
  have hbounded : BddAbove rates := ⟨1, hupper⟩
  have hnonneg : 0 ≤ sSup rates := by
    by_cases hne : rates.Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hc0 : 0 ≤ c := by
        obtain ⟨v, _, _, rfl⟩ := hc
        exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact hc0.trans (le_csSup hbounded hc)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hle : sSup rates ≤ 1 := by
    by_cases hne : rates.Nonempty
    · exact csSup_le hne hupper
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      norm_num
  refine ⟨hnonneg, hle, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · subst v
    simp [applyM, piNorm, piInner]
  · refine (div_le_iff₀ (piNorm_pos_of_ne_zero hpos hv0)).mp ?_
    exact le_csSup hbounded ⟨v, hv0, hv, rfl⟩

private theorem applyM_pow_zero (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    applyM (fun x y => (Matrix.of M ^ 0) x y) v = v := by
  change (Matrix.of M ^ 0) *ᵥ v = v
  rw [pow_zero, Matrix.one_mulVec]

private theorem applyM_pow_succ (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (d : ℕ) :
    applyM (fun x y => (Matrix.of M ^ (d + 1)) x y) v = applyM M (applyM (fun x y => (Matrix.of M ^ d) x y) v) := by
  change (Matrix.of M ^ (d + 1)) *ᵥ v = Matrix.of M *ᵥ ((Matrix.of M ^ d) *ᵥ v)
  rw [pow_succ', Matrix.mulVec_mulVec]

theorem piMean_applyM_pow_eq {M : Fin n → Fin n → ℝ} {π : Fin n → ℝ}
    (hπ : IsStationaryDist M π) (v : Fin n → ℝ) (d : ℕ) :
    piMean π (applyM (fun x y => (Matrix.of M ^ d) x y) v) = piMean π v := by
  induction d with
  | zero => rw [applyM_pow_zero]
  | succ d ih => rw [applyM_pow_succ, piMean_applyM_eq hπ, ih]

theorem piNorm_applyM_pow_centered {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (v : Fin n → ℝ) (hv : piMean π v = 0) (d : ℕ) :
    piNorm π (applyM (fun x y => (Matrix.of M ^ d) x y) v) ≤ specNorm M π ^ d * piNorm π v := by
  obtain ⟨hnonneg, _, hstep⟩ := specNorm_facts hM hπ (stationary_pos_of_ergodic hErg hπ)
  induction d with
  | zero => rw [applyM_pow_zero, pow_zero, one_mul]
  | succ d ih =>
    rw [applyM_pow_succ, pow_succ', mul_assoc]
    have hd : piMean π (applyM (fun x y => (Matrix.of M ^ d) x y) v) = 0 :=
      (piMean_applyM_pow_eq hπ v d).trans hv
    exact (hstep _ hd).trans (mul_le_mul_of_nonneg_left ih hnonneg)

private def center (π v : Fin n → ℝ) : Fin n → ℝ :=
  fun x => v x - piMean π v

private theorem piNorm_sq {π : Fin n → ℝ} (hπ : ∀ x, 0 ≤ π x) (v : Fin n → ℝ) :
    piNorm π v ^ 2 = piInner π v v :=
  Real.sq_sqrt (piInner_sq_nonneg hπ v)

private theorem piNorm_nonneg (π v : Fin n → ℝ) : 0 ≤ piNorm π v :=
  Real.sqrt_nonneg _

private theorem piMean_center_eq_zero {π : Fin n → ℝ} (hπ : ∑ x, π x = 1)
    (v : Fin n → ℝ) : piMean π (center π v) = 0 := by
  have hconstant : ∑ x, π x * piMean π v = piMean π v := by
    rw [← Finset.sum_mul, hπ, one_mul]
  calc
    piMean π (center π v) = piMean π v - ∑ x, π x * piMean π v := by
      change (∑ x, π x * (v x - piMean π v)) = _
      simp only [mul_sub, Finset.sum_sub_distrib, piMean]
    _ = 0 := by rw [hconstant, sub_self]

private theorem applyM_pow_center_eq {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    {π : Fin n → ℝ} (hπ : IsStationaryDist M π) (v : Fin n → ℝ) (d : ℕ) :
    applyM (fun x y => (Matrix.of M ^ d) x y) (center π v) =
      center π (applyM (fun x y => (Matrix.of M ^ d) x y) v) := by
  have hstep (w : Fin n → ℝ) : applyM M (center π w) = center π (applyM M w) := by
    funext x
    change (∑ y, M x y * (w y - piMean π w)) =
      (∑ y, M x y * w y) - piMean π (applyM M w)
    rw [piMean_applyM_eq hπ]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 x, one_mul]
  induction d with
  | zero => simp only [applyM_pow_zero]
  | succ d ih => simp only [applyM_pow_succ, ih, hstep]

private theorem piInner_center_decomposition {π : Fin n → ℝ} (hπ : ∑ x, π x = 1)
    (u v : Fin n → ℝ) :
    piInner π u v = piMean π u * piMean π v + piInner π (center π u) (center π v) := by
  have hu : ∑ x, π x * u x * piMean π v = piMean π u * piMean π v := by
    exact (Finset.sum_mul Finset.univ _ _).symm
  have hv : ∑ x, π x * v x * piMean π u = piMean π v * piMean π u := by
    exact (Finset.sum_mul Finset.univ _ _).symm
  have hc : ∑ x, π x * piMean π u * piMean π v = piMean π u * piMean π v := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hπ, one_mul]
  have he : piInner π (center π u) (center π v) =
      ∑ x, (π x * u x * v x - π x * u x * piMean π v -
        π x * v x * piMean π u + π x * piMean π u * piMean π v) := by
    unfold piInner center
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu, hv, hc]
  change piInner π u v =
    piMean π u * piMean π v +
      (piInner π u v - piMean π u * piMean π v - piMean π v * piMean π u +
        piMean π u * piMean π v)
  ring

private theorem piInner_le_piNorm_mul {π : Fin n → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (u v : Fin n → ℝ) :
    piInner π u v ≤ piNorm π u * piNorm π v := by
  have hm (a b : Fin n → ℝ) (x : Fin n) :
      (Real.sqrt (π x) * a x) * (Real.sqrt (π x) * b x) = π x * a x * b x := by
    calc
      _ = Real.sqrt (π x) ^ 2 * a x * b x := by ring
      _ = _ := by rw [Real.sq_sqrt (hπ x)]
  have hs (a : Fin n → ℝ) (x : Fin n) :
      (Real.sqrt (π x) * a x)^2 = π x * a x * a x := by
    rw [pow_two, hm]
  simpa only [hm, hs, piInner, piNorm] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x => Real.sqrt (π x) * u x) (fun x => Real.sqrt (π x) * v x))

private theorem piInner_gap_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (u v : Fin n → ℝ) (d : ℕ) :
    piInner π u (applyM (fun x y => (Matrix.of M ^ d) x y) v) ≤
      piMean π u * piMean π v +
        specNorm M π ^ d * (piNorm π (center π u) * piNorm π (center π v)) := by
  rw [piInner_center_decomposition hπ.2.1, piMean_applyM_pow_eq hπ,
    ← applyM_pow_center_eq hM hπ]
  have hmix := piNorm_applyM_pow_centered hM hErg hπ (center π v)
    (piMean_center_eq_zero hπ.2.1 v) d
  apply add_le_add_right
  calc
    _ ≤ piNorm π (center π u) *
        piNorm π (applyM (fun x y => (Matrix.of M ^ d) x y) (center π v)) :=
      piInner_le_piNorm_mul hπ.1 _ _
    _ ≤ piNorm π (center π u) * (specNorm M π ^ d * piNorm π (center π v)) :=
      mul_le_mul_of_nonneg_left hmix (piNorm_nonneg _ _)
    _ = _ := by ring

private theorem gap_sqrt_energy_bound {π f : Fin n → ℝ}
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {μ : ℝ} (hmean : piMean π f = μ)
    (a : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let u := fun x => Real.sqrt (f x) * a x
    piMean π u ^ 2 + r * piNorm π (center π u)^2 ≤
      (μ + r * (1 - μ)) * piNorm π a ^ 2 := by
  intro u
  have hmean_sq : piMean π u ^ 2 ≤ μ * piNorm π a ^ 2 := by
    rw [← hmean, piNorm_sq hπ0]
    unfold piMean piInner
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun x _ => mul_nonneg (hπ0 x) (hf x).1)
      (fun x _ => by rw [mul_assoc, ← sq]; exact mul_nonneg (hπ0 x) (sq_nonneg _))
      (fun x _ => by
        change (π x * (Real.sqrt (f x) * a x)) ^ 2 ≤
          (π x * f x) * (π x * a x * a x)
        simp only [mul_pow, Real.sq_sqrt (hf x).1]
        apply le_of_eq
        ring)
  have hnorm_sq : piNorm π u ^ 2 ≤ piNorm π a ^ 2 := by
    rw [piNorm_sq hπ0, piNorm_sq hπ0]
    apply Finset.sum_le_sum
    intro x _
    change π x * (Real.sqrt (f x) * a x) * (Real.sqrt (f x) * a x) ≤ π x * a x * a x
    rw [mul_assoc (π x), ← sq, mul_pow, Real.sq_sqrt (hf x).1, mul_assoc (π x), ← sq]
    apply mul_le_mul_of_nonneg_left _ (hπ0 x)
    exact mul_le_of_le_one_left (sq_nonneg _) (hf x).2
  have hvariance : piNorm π u ^ 2 = piMean π u ^ 2 + piNorm π (center π u)^2 := by
    rw [piNorm_sq hπ0, piNorm_sq hπ0, pow_two (piMean π u)]
    exact piInner_center_decomposition hπ1 u u
  calc
    _ = (1 - r) * piMean π u ^ 2 + r * piNorm π u ^ 2 := by rw [hvariance]; ring
    _ ≤ (1 - r) * (μ * piNorm π a ^ 2) + r * piNorm π a ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hmean_sq (sub_nonneg.mpr hr1))
        (mul_le_mul_of_nonneg_left hnorm_sq hr0)
    _ = _ := by ring

private theorem two_term_cauchy (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) := by
  have hs : (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
    nlinarith only [sq_nonneg (a*d - b*c)]
  exact (Real.le_sqrt_of_sq_le hs).trans_eq (Real.sqrt_mul (by positivity) _)

theorem weighted_gap_inner_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (f g a b : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (μ : ℝ) (hmf : piMean π f = μ) (hmg : piMean π g = μ) (d : ℕ) :
    piInner π (fun x => Real.sqrt (f x) * a x)
      (applyM (fun x y => (Matrix.of M ^ d) x y) (fun x => Real.sqrt (g x) * b x)) ≤
      (μ + specNorm M π ^ d * (1 - μ)) * (piNorm π a * piNorm π b) := by
  let u := fun x => Real.sqrt (f x) * a x
  let v := fun x => Real.sqrt (g x) * b x
  let r := specNorm M π ^ d
  let B := μ + r * (1 - μ)
  change piInner π u (applyM (fun x y => (Matrix.of M ^ d) x y) v) ≤ _
  obtain ⟨hr0, hr1, _⟩ := specNorm_facts hM hπ (stationary_pos_of_ergodic hErg hπ)
  have hd0 : 0 ≤ r := pow_nonneg hr0 d
  have hd1 : r ≤ 1 := pow_le_one₀ hr0 hr1
  have hμ0 : 0 ≤ μ := by
    rw [← hmf]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hπ.1 x) (hf x).1)
  have hB0 : 0 ≤ B := calc
    0 ≤ (1 - r) * μ + r :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hμ0) hd0
    _ = B := by dsimp [B]; ring
  have hbound (w c : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hmw : piMean π w = μ) :
      let z := fun x => Real.sqrt (w x) * c x
      Real.sqrt (piMean π z ^ 2 + (Real.sqrt r * piNorm π (center π z))^2) ≤
        Real.sqrt B * piNorm π c := by
    intro z
    rw [mul_pow, Real.sq_sqrt hd0, ← Real.sqrt_sq (piNorm_nonneg π c),
      ← Real.sqrt_mul hB0]
    exact Real.sqrt_le_sqrt (gap_sqrt_energy_bound hπ.1 hπ.2.1 hw hmw c hd0 hd1)
  calc
    _ ≤ piMean π u * piMean π v + r * (piNorm π (center π u) * piNorm π (center π v)) :=
      piInner_gap_le hM hErg hπ u v d
    _ = piMean π u * piMean π v +
        (Real.sqrt r * piNorm π (center π u)) * (Real.sqrt r * piNorm π (center π v)) := by
      calc
        _ = piMean π u * piMean π v +
            Real.sqrt r ^ 2 * (piNorm π (center π u) * piNorm π (center π v)) := by
          rw [Real.sq_sqrt hd0]
        _ = _ := by ring
    _ ≤ _ := (two_term_cauchy _ _ _ _).trans (by
      calc
        _ ≤ (Real.sqrt B * piNorm π a) * (Real.sqrt B * piNorm π b) :=
          mul_le_mul (hbound f a hf hmf) (hbound g b hg hmg) (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (piNorm_nonneg _ _))
        _ = B * (piNorm π a * piNorm π b) := by
          calc
            _ = Real.sqrt B ^ 2 * (piNorm π a * piNorm π b) := by ring
            _ = _ := by rw [Real.sq_sqrt hB0])

noncomputable def weightedGap (M : Fin n → Fin n → ℝ) (f g : Fin n → ℝ)
    (d : ℕ) (b : Fin n → ℝ) : Fin n → ℝ :=
  fun x => Real.sqrt (f x) *
    applyM (fun x y => (Matrix.of M ^ d) x y) (fun y => Real.sqrt (g y) * b y) x

theorem piNorm_weightedGap_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (f g b : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (μ : ℝ) (hmf : piMean π f = μ) (hmg : piMean π g = μ) (d : ℕ) :
    piNorm π (weightedGap M f g d b) ≤
      (μ + specNorm M π ^ d * (1 - μ)) * piNorm π b := by
  let u := weightedGap M f g d b
  change piNorm π u ≤ _
  have hμ : 0 ≤ μ := by
    rw [← hmf]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hπ.1 x) (hf x).1)
  have hμ1 : μ ≤ 1 := by
    rw [← hmf, ← hπ.2.1]
    exact Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right (hπ.1 x) (hf x).2)
  obtain ⟨hnonneg, _, _⟩ := specNorm_facts hM hπ (stationary_pos_of_ergodic hErg hπ)
  have hB : 0 ≤ μ + specNorm M π ^ d * (1 - μ) :=
    add_nonneg hμ (mul_nonneg (pow_nonneg hnonneg d) (sub_nonneg.mpr hμ1))
  by_cases hu : u = 0
  · rw [hu]
    have hnorm : piNorm π (0 : Fin n → ℝ) = 0 := by simp [piNorm, piInner]
    rw [hnorm]
    exact mul_nonneg hB (piNorm_nonneg _ _)
  · have hpos := piNorm_pos_of_ne_zero (stationary_pos_of_ergodic hErg hπ) hu
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    calc
      piNorm π u * piNorm π u = piInner π u u := by rw [← pow_two, piNorm_sq hπ.1]
      _ = piInner π (fun x => Real.sqrt (f x) * u x)
          (applyM (fun x y => (Matrix.of M ^ d) x y) (fun y => Real.sqrt (g y) * b y)) := by
        unfold piInner
        refine Finset.sum_congr rfl (fun x _ => ?_)
        change π x * u x *
            (Real.sqrt (f x) *
              applyM (fun x y => (Matrix.of M ^ d) x y) (fun y => Real.sqrt (g y) * b y) x) =
          π x * (Real.sqrt (f x) * u x) *
            applyM (fun x y => (Matrix.of M ^ d) x y) (fun y => Real.sqrt (g y) * b y) x
        ring
      _ ≤ (μ + specNorm M π ^ d * (1 - μ)) * (piNorm π u * piNorm π b) :=
        weighted_gap_inner_le hM hErg hπ f g u b hf hg μ hmf hmg d
      _ = _ := by ring

private theorem piNorm_sqrt_eq {π f : Fin n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    piNorm π (fun x => Real.sqrt (f x)) = Real.sqrt (piMean π f) := by
  unfold piNorm piInner piMean
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, Real.mul_self_sqrt (hf x)]

noncomputable def weightedTail (M : Fin n → Fin n → ℝ) :
    (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) → (Fin k → ℕ) → Fin n → ℝ
  | 0, f, _ => fun x => Real.sqrt (f 0 x)
  | k + 1, f, d => weightedGap M (f 0) (f (Fin.succ 0)) (d 0)
      (weightedTail M k (fun j => f j.succ) (fun j => d j.succ))

theorem piNorm_weightedTail_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (μ : ℝ) (k : ℕ) (f : Fin (k + 1) → Fin n → ℝ) (d : Fin k → ℕ)
    (hf : ∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) (hm : ∀ j, piMean π (f j) = μ) :
    piNorm π (weightedTail M k f d) ≤ Real.sqrt μ *
      ∏ j : Fin k, (μ + specNorm M π ^ d j * (1 - μ)) := by
  have hμ : 0 ≤ μ := by
    rw [← hm 0]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hπ.1 x) (hf 0 x).1)
  have hμ1 : μ ≤ 1 := by
    rw [← hm 0, ← hπ.2.1]
    exact Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right (hπ.1 x) (hf 0 x).2)
  obtain ⟨hlambda, _, _⟩ := specNorm_facts hM hπ (stationary_pos_of_ergodic hErg hπ)
  induction k with
  | zero => simp only [weightedTail, piNorm_sqrt_eq (fun x => (hf 0 x).1), hm, Fin.prod_univ_zero,
      mul_one, le_refl]
  | succ k ih =>
    rw [weightedTail, Fin.prod_univ_succ]
    calc
      _ ≤ (μ + specNorm M π ^ d 0 * (1 - μ)) *
          piNorm π (weightedTail M k (fun j => f j.succ) (fun j => d j.succ)) :=
        piNorm_weightedGap_le hM hErg hπ (f 0) (f (Fin.succ 0)) _ (hf _) (hf _) μ (hm _) (hm _) _
      _ ≤ (μ + specNorm M π ^ d 0 * (1 - μ)) *
          (Real.sqrt μ * ∏ j : Fin k, (μ + specNorm M π ^ d j.succ * (1 - μ))) :=
        mul_le_mul_of_nonneg_left (ih _ _ (fun j => hf j.succ) (fun j => hm j.succ))
          (add_nonneg hμ (mul_nonneg (pow_nonneg hlambda _) (sub_nonneg.mpr hμ1)))
      _ = _ := by ring

noncomputable def backwardProduct (M : Fin n → Fin n → ℝ) :
    (T : ℕ) → (Fin (T + 1) → Fin n → ℝ) → Fin n → ℝ
  | 0, f => f 0
  | T + 1, f => fun x => f 0 x * applyM M (backwardProduct M T (fun j => f j.succ)) x

theorem pathExp_prod_eq_backward (M : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (T : ℕ) (f : Fin (T + 1) → Fin n → ℝ) :
    pathExp φ M T (fun w => ∏ j, f j (w j)) =
      ∑ x, φ x * backwardProduct M T f x := by
  classical
  induction T generalizing φ with
  | zero =>
    let e := Fin.consEquiv (fun _ : Fin 1 => Fin n)
    unfold pathExp
    rw [← e.sum_comp (fun w => pathProb φ M 0 w * ∏ j, f j (w j)), Fintype.sum_prod_type]
    simp [e, pathProb, backwardProduct]
  | succ T ih =>
    have split (x : Fin n) (w : Fin (T + 1) → Fin n) :
        pathProb φ M (T + 1) (Fin.cons x w) = φ x * pathProb (M x) M T w := by
      have hshift (s : Fin T) : s.succ.castSucc = s.castSucc.succ := by
        ext
        rfl
      unfold pathProb
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hshift]
    calc
      pathExp φ M (T + 1) (fun w => ∏ j, f j (w j)) =
          ∑ x, (φ x * f 0 x) * pathExp (M x) M T (fun w => ∏ j, f j.succ (w j)) := by
        let e := Fin.consEquiv (fun _ : Fin (T + 1 + 1) => Fin n)
        unfold pathExp
        rw [← e.sum_comp (fun w => pathProb φ M (T + 1) w * ∏ j, f j (w j)),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        change pathProb φ M (T + 1) (Fin.cons x w) *
            (∏ j, f j (Fin.cons (α := fun _ => Fin n) x w j)) =
          (φ x * f 0 x) * (pathProb (M x) M T w * ∏ j, f j.succ (w j))
        rw [split, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      _ = _ := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [ih]
        change φ x * f 0 x * (∑ y, M x y * backwardProduct M T (fun j => f j.succ) y) =
          φ x * (f 0 x * (∑ y, M x y * backwardProduct M T (fun j => f j.succ) y))
        rw [mul_assoc]

private theorem piNorm_applyM_pow_le {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    {π : Fin n → ℝ} (hπ : IsStationaryDist M π) (v : Fin n → ℝ) (d : ℕ) :
    piNorm π (applyM (fun x y => (Matrix.of M ^ d) x y) v) ≤ piNorm π v := by
  induction d with
  | zero => rw [applyM_pow_zero]
  | succ d ih =>
    rw [applyM_pow_succ]
    exact (piNorm_applyM_le hM hπ _).trans ih

private theorem piNorm_sqrt_mul_le {π f : Fin n → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : Fin n → ℝ) :
    piNorm π (fun x => Real.sqrt (f x) * a x) ≤ piNorm π a := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro x _
  change π x * (Real.sqrt (f x) * a x) * (Real.sqrt (f x) * a x) ≤ π x * a x * a x
  rw [mul_assoc (π x), ← sq, mul_pow, Real.sq_sqrt (hf x).1, mul_assoc (π x), ← sq]
  apply mul_le_mul_of_nonneg_left _ (hπ x)
  exact mul_le_of_le_one_left (sq_nonneg _) (hf x).2

private theorem piNorm_density_eq {π : Fin n → ℝ} (hπ : ∀ x, 0 < π x)
    (φ : Fin n → ℝ) : piNorm π (fun x => φ x / π x) = piInvNorm π φ := by
  unfold piNorm piInvNorm piInner
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  field_simp [ne_of_gt (hπ x)]

theorem weightedTail_endpoint_bounds {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (hErg : IsErgodic M) {π : Fin n → ℝ} (hπ : IsStationaryDist M π)
    (φ : Fin n → ℝ) (μ : ℝ) (k e : ℕ) (f : Fin (k + 1) → Fin n → ℝ) (d : Fin k → ℕ)
    (hf : ∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) (hm : ∀ j, piMean π (f j) = μ) :
    let v := fun x => Real.sqrt (f 0 x) * weightedTail M k f d x
    let w := applyM (fun x y => (Matrix.of M ^ e) x y) v
    let c := ∏ j : Fin k, (μ + specNorm M π ^ d j * (1 - μ))
    (∑ x, φ x * w x) ≤ piInvNorm π φ * Real.sqrt μ * c ∧
      (∑ x, π x * w x) ≤ μ * c := by
  intro v w c
  let b := weightedTail M k f d
  have hbound : piNorm π b ≤ Real.sqrt μ * c := piNorm_weightedTail_le hM hErg hπ μ k f d hf hm
  have hpos := stationary_pos_of_ergodic hErg hπ
  have hμ0 : 0 ≤ μ := by
    rw [← hm 0]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hπ.1 x) (hf 0 x).1)
  constructor
  · calc
      (∑ x, φ x * w x) = piInner π (fun x => φ x / π x) w := by
        unfold piInner
        refine Finset.sum_congr rfl (fun x _ => ?_)
        field_simp [ne_of_gt (hpos x)]
      _ ≤ piNorm π (fun x => φ x / π x) * piNorm π w := piInner_le_piNorm_mul hπ.1 _ _
      _ = piInvNorm π φ * piNorm π w := by rw [piNorm_density_eq hpos]
      _ ≤ piInvNorm π φ * piNorm π v :=
        mul_le_mul_of_nonneg_left (piNorm_applyM_pow_le hM hπ v e) (Real.sqrt_nonneg _)
      _ ≤ piInvNorm π φ * piNorm π b :=
        mul_le_mul_of_nonneg_left (piNorm_sqrt_mul_le hπ.1 (hf 0) b) (Real.sqrt_nonneg _)
      _ ≤ piInvNorm π φ * (Real.sqrt μ * c) :=
        mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
      _ = _ := by ring
  · calc
      (∑ x, π x * w x) = piMean π w := rfl
      _ = piMean π v := piMean_applyM_pow_eq hπ v e
      _ = piInner π (fun x => Real.sqrt (f 0 x)) b := by
        unfold piMean piInner
        refine Finset.sum_congr rfl (fun x _ => ?_)
        change π x * (Real.sqrt (f 0 x) * b x) = π x * Real.sqrt (f 0 x) * b x
        rw [mul_assoc]
      _ ≤ piNorm π (fun x => Real.sqrt (f 0 x)) * piNorm π b := piInner_le_piNorm_mul hπ.1 _ _
      _ = Real.sqrt μ * piNorm π b := by rw [piNorm_sqrt_eq (fun x => (hf 0 x).1), hm]
      _ ≤ Real.sqrt μ * (Real.sqrt μ * c) := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
      _ = μ * c := by rw [← mul_assoc, Real.mul_self_sqrt hμ0]

private theorem applyM_const {M : Fin n → Fin n → ℝ} (hM : IsStochastic M) (a : ℝ) :
    applyM M (fun _ => a) = fun _ => a := by
  funext x
  simp only [applyM, ← Finset.sum_mul, hM.2 x, one_mul]

private theorem backwardProduct_ones {M : Fin n → Fin n → ℝ} (hM : IsStochastic M) (T : ℕ) :
    backwardProduct M T (fun _ _ => 1) = fun _ => 1 := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [backwardProduct, ih, applyM_const hM, one_mul]

private noncomputable def observeAt {T k : ℕ} (i : Fin (k + 1) → Fin (T + 1))
    (f : Fin (k + 1) → Fin n → ℝ) (s : Fin (T + 1)) : Fin n → ℝ := by
  classical
  exact if h : ∃ j, i j = s then f (Classical.choose h) else fun _ => 1

private theorem observeAt_selected {T k : ℕ} {i : Fin (k + 1) → Fin (T + 1)}
    (hi : StrictMono i) (f : Fin (k + 1) → Fin n → ℝ) (j : Fin (k + 1)) :
    observeAt i f (i j) = f j := by
  classical
  have h : ∃ a, i a = i j := ⟨j, rfl⟩
  unfold observeAt
  rw [dif_pos h, hi.injective (Classical.choose_spec h)]

private theorem observeAt_unselected {T k : ℕ} {i : Fin (k + 1) → Fin (T + 1)}
    (f : Fin (k + 1) → Fin n → ℝ) (s : Fin (T + 1)) (h : ¬ ∃ j, i j = s) :
    observeAt i f s = fun _ => 1 := by
  classical
  simp [observeAt, h]

private theorem observeAt_prod {T k : ℕ} {i : Fin (k + 1) → Fin (T + 1)}
    (hi : StrictMono i) (f : Fin (k + 1) → Fin n → ℝ) (w : Fin (T + 1) → Fin n) :
    (∏ s, observeAt i f s (w s)) = ∏ j, f j (w (i j)) := by
  classical
  let e : Fin (k + 1) ↪ Fin (T + 1) := ⟨i, hi.injective⟩
  calc
    _ = ∏ s ∈ Finset.univ.map e, observeAt i f s (w s) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) (fun s _ hs => ?_)
      rw [observeAt_unselected f s]
      rintro ⟨j, rfl⟩
      exact hs (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = _ := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl (fun j _ => congrFun (observeAt_selected hi f j) (w (i j)))

private def scheduleGaps {T k : ℕ} (i : Fin (k + 1) → Fin (T + 1)) : Fin k → ℕ :=
  fun j => (i j.succ : ℕ) - (i j.castSucc : ℕ)

private noncomputable def unweightedTail (M : Fin n → Fin n → ℝ) :
    (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) → (Fin k → ℕ) → Fin n → ℝ
  | 0, f, _ => f 0
  | k + 1, f, d => fun x => f 0 x *
      applyM (fun x y => (Matrix.of M ^ d 0) x y)
        (unweightedTail M k (fun j => f j.succ) (fun j => d j.succ)) x

private theorem unweightedTail_eq_weighted (M : Fin n → Fin n → ℝ) (k : ℕ)
    (f : Fin (k + 1) → Fin n → ℝ) (d : Fin k → ℕ) (hf : ∀ j x, 0 ≤ f j x) :
    unweightedTail M k f d = fun x => Real.sqrt (f 0 x) * weightedTail M k f d x := by
  induction k with
  | zero =>
    funext x
    simp only [unweightedTail, weightedTail, Real.mul_self_sqrt (hf 0 x)]
  | succ k ih =>
    have ht := ih (fun j => f j.succ) (fun j => d j.succ) (fun j => hf j.succ)
    funext x
    simp only [unweightedTail, weightedTail, weightedGap, ht, ← mul_assoc,
      Real.mul_self_sqrt (hf 0 x)]

private theorem fin_one_eq_zero (a : Fin 1) : a = 0 := by
  apply Fin.ext
  have ha := a.isLt
  simp only [Fin.val_zero]
  omega

private theorem backwardProduct_sparse {M : Fin n → Fin n → ℝ} (hM : IsStochastic M)
    (T k : ℕ) (i : Fin (k + 1) → Fin (T + 1)) (hi : StrictMono i)
    (f : Fin (k + 1) → Fin n → ℝ) :
    backwardProduct M T (observeAt i f) =
      applyM (fun x y => (Matrix.of M ^ (i 0 : ℕ)) x y)
        (unweightedTail M k f (scheduleGaps i)) := by
  induction T generalizing k with
  | zero =>
    have hz : i 0 = 0 := fin_one_eq_zero _
    rw [hz, Fin.val_zero, applyM_pow_zero]
    cases k with
    | zero =>
      rw [backwardProduct, unweightedTail]
      simpa only [hz] using observeAt_selected hi f 0
    | succ k =>
      have hlt : (0 : Fin (k + 1 + 1)) < (0 : Fin (k + 1)).succ := by
        exact Nat.succ_pos _
      exact ((ne_of_lt (hi hlt)) ((fin_one_eq_zero _).trans (fin_one_eq_zero _).symm)).elim
  | succ T ih =>
    by_cases hzero : i 0 = 0
    · have hhead : observeAt i f 0 = f 0 := by
        simpa only [hzero] using observeAt_selected hi f 0
      rw [hzero, Fin.val_zero, applyM_pow_zero, backwardProduct, hhead]
      cases k with
      | zero =>
        have ht : (fun s : Fin (T + 1) => observeAt i f s.succ) = fun _ _ => 1 := by
          funext s
          apply observeAt_unselected
          rintro ⟨j, hj⟩
          have hj0 : j = 0 := fin_one_eq_zero _
          rw [hj0, hzero] at hj
          exact Fin.succ_ne_zero _ hj.symm
        rw [ht, backwardProduct_ones hM, applyM_const hM, unweightedTail]
        funext x
        exact mul_one _
      | succ k =>
        have hpos (j : Fin (k + 1)) : i j.succ ≠ 0 := by
          have hlt : (0 : Fin (k + 1 + 1)) < j.succ := by exact Nat.succ_pos _
          have hj := hi hlt
          rw [hzero] at hj
          exact ne_of_gt hj
        let q (j : Fin (k + 1)) : Fin (T + 1) := (i j.succ).pred (hpos j)
        have hs (j : Fin (k + 1)) : (q j).succ = i j.succ := Fin.succ_pred _ _
        have hq : StrictMono q := by
          intro a b hab
          apply Fin.succ_lt_succ_iff.mp
          rw [hs, hs]
          exact hi (Fin.succ_lt_succ_iff.mpr hab)
        have ht : (fun s : Fin (T + 1) => observeAt i f s.succ) =
            observeAt q (fun j => f j.succ) := by
          funext s
          by_cases hs' : ∃ j, q j = s
          · obtain ⟨j, rfl⟩ := hs'
            rw [hs j, observeAt_selected hi, observeAt_selected hq]
          · rw [observeAt_unselected _ _ hs']
            apply observeAt_unselected
            rintro ⟨j, hj⟩
            cases j using Fin.cases with
            | zero =>
              rw [hzero] at hj
              exact Fin.succ_ne_zero _ hj.symm
            | succ j => exact hs' ⟨j, Fin.succ_inj.mp ((hs j).trans hj)⟩
        have hgap0 : scheduleGaps i 0 = (q 0 : ℕ) + 1 := by
          change (i (Fin.succ 0) : ℕ) - (i (Fin.castSucc 0) : ℕ) = _
          rw [Fin.castSucc_zero, hzero, Fin.val_zero, Nat.sub_zero, ← hs]
          rfl
        have hgap : (fun j => scheduleGaps i j.succ) = scheduleGaps q := by
          funext j
          have hswap : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
          change (i j.succ.succ : ℕ) - (i j.succ.castSucc : ℕ) =
            (q j.succ : ℕ) - (q j.castSucc : ℕ)
          rw [hswap, ← hs j.succ, ← hs j.castSucc]
          simp
        rw [ht, ih k q hq, unweightedTail, hgap0, hgap, applyM_pow_succ]
    · have hpos (j : Fin (k + 1)) : i j ≠ 0 := by
        intro hj
        apply hzero
        exact le_antisymm (hj ▸ hi.monotone (Fin.zero_le j)) (Fin.zero_le _)
      let q (j : Fin (k + 1)) : Fin (T + 1) := (i j).pred (hpos j)
      have hs (j : Fin (k + 1)) : (q j).succ = i j := Fin.succ_pred _ _
      have hq : StrictMono q := by
        intro a b hab
        apply Fin.succ_lt_succ_iff.mp
        rw [hs, hs]
        exact hi hab
      have hhead : observeAt i f 0 = fun _ => 1 :=
        observeAt_unselected f 0 (fun ⟨j, hj⟩ => hpos j hj)
      have ht : (fun s : Fin (T + 1) => observeAt i f s.succ) = observeAt q f := by
        funext s
        by_cases hq' : ∃ j, q j = s
        · obtain ⟨j, rfl⟩ := hq'
          rw [hs j, observeAt_selected hi, observeAt_selected hq]
        · rw [observeAt_unselected _ _ hq']
          apply observeAt_unselected
          rintro ⟨j, hj⟩
          exact hq' ⟨j, Fin.succ_inj.mp ((hs j).trans hj)⟩
      have hgap : scheduleGaps i = scheduleGaps q := by
        funext j
        change (i j.succ : ℕ) - (i j.castSucc : ℕ) = (q j.succ : ℕ) - (q j.castSucc : ℕ)
        rw [← hs j.succ, ← hs j.castSucc]
        simp
      have hstart : (i 0 : ℕ) = (q 0 : ℕ) + 1 := by
        rw [← hs 0]
        rfl
      rw [backwardProduct, hhead, ht, ih k q hq, hstart, hgap, applyM_pow_succ]
      funext x
      exact one_mul _

theorem markov_theorem_5_1 {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : FiniteTD.Markov.IsStochastic M)
    (hErg : IsErgodic M) (π : Fin n → ℝ) (hπ : FiniteTD.Markov.IsStationaryDist M π)
    (φ : Fin n → ℝ) (_hφ0 : ∀ x, 0 ≤ φ x) (_hφ1 : ∑ x, φ x = 1)
    (T : ℕ) (f : Fin (T + 1) → Fin n → ℝ) (hf : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (μ₀ : ℝ) (hmean : ∀ s, piMean π (f s) = μ₀)
    (k : ℕ) (i : Fin (k + 1) → Fin (T + 1)) (hi : StrictMono i) :
    FiniteTD.Markov.pathExp φ M T (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) ≤
      piInvNorm π φ * Real.sqrt μ₀ *
        ∏ j : Fin k, (μ₀ + specNorm M π ^ ((i j.succ : ℕ) - (i j.castSucc : ℕ)) * (1 - μ₀)) ∧
    FiniteTD.Markov.pathExp π M T (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) ≤
      μ₀ * ∏ j : Fin k, (μ₀ + specNorm M π ^ ((i j.succ : ℕ) - (i j.castSucc : ℕ)) * (1 - μ₀)) := by
  let g := fun j => f (i j)
  have hpath (ψ : Fin n → ℝ) :
      pathExp ψ M T (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) =
      ∑ x, ψ x * applyM (fun x y => (Matrix.of M ^ (i 0 : ℕ)) x y)
        (fun x => Real.sqrt (g 0 x) * weightedTail M k g (scheduleGaps i) x) x := by
    rw [show (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) =
        (fun w => ∏ s, observeAt i g s (w s)) from
      funext (fun w => (observeAt_prod hi g w).symm),
      pathExp_prod_eq_backward, backwardProduct_sparse hM T k i hi,
      unweightedTail_eq_weighted M k g (scheduleGaps i) (fun j x => (hf (i j) x).1)]
  rw [hpath φ, hpath π]
  exact weightedTail_endpoint_bounds hM hErg hπ φ μ₀ k (i 0 : ℕ) g (scheduleGaps i)
    (fun j => hf (i j)) (fun j => hmean (i j))

end ProdMomentConc.Supplement

#print axioms ProdMomentConc.Supplement.piNorm_applyM_pow_centered

#print axioms ProdMomentConc.Supplement.weighted_gap_inner_le

#print axioms ProdMomentConc.Supplement.piNorm_weightedTail_le
#print axioms ProdMomentConc.Supplement.pathExp_prod_eq_backward

#print axioms ProdMomentConc.Supplement.weightedTail_endpoint_bounds

#print axioms ProdMomentConc.Supplement.markov_theorem_5_1

end

namespace ProdMomentConc.Supplement

/-- **Theorem 5.1 (spectral product bound for Markov chains).** Saks, Srinivasan, Valieva,
*Concentration from Product Moments via an Additional Element of Randomness*, arXiv:2608.04125
(held version, sha256 5218e9d0…), Theorem 5.1, p.24 (setting pp.23–24, Definition 2.8 p.11; proof
App. C.1, pp.42–43).

Let `M` be an ergodic Markov chain on `[n]` with stationary distribution `π`, `λ = λ(M)` its
`L²(π)` spectral norm, `φ` the initial distribution of `v₁`, and `fᵢ : [n] → [0,1]` with common
stationary mean `E_π fᵢ = µ`. Fix times `1 ≤ i₁ < ⋯ < i_k ≤ t` with gaps `g_j = i_{j+1} − i_j`. Then
`E_φ[∏_{j=1}^k f_{i_j}(v_{i_j})] ≤ ‖φ‖_{π⁻¹} √µ ∏_{j=1}^{k−1} (µ + λ^{g_j}(1 − µ))`, and, if `φ = π`,
`E_π[∏_{j=1}^k f_{i_j}(v_{i_j})] ≤ µ ∏_{j=1}^{k−1} (µ + λ^{g_j}(1 − µ))`.

**Formalization Note.**
* Stochastic matrix, stationary distribution and the expectation over the walk are the published
  `FiniteTD.Markov.IsStochastic`, `IsStationaryDist` and `pathExp`:
  `pathExp φ M T F = ∑_w φ(w₀) ∏_s M(w_s, w_{s+1}) F(w)` over walks `w : Fin (T+1) → Fin n`.
* Indexing is 0-based: the walk `(v₁, …, v_t)` is `w : Fin (T+1) → Fin n` with `t = T + 1` and
  `v_s = w (s − 1)`; the observable `f_s` is `f ⟨s − 1⟩`.
* The paper's `k` sampled times are `i : Fin (k+1) → Fin (T+1)` (so the paper's `k` is `k + 1` here,
  and `k + 1 ≥ 1` is automatic), strictly increasing; the `k` gaps are
  `g_j = i (j+1) − i j` (natural numbers, positive by strict monotonicity).
* `λ(M)` is `specNorm M π` (Definition 2.8: the operator norm on mean-zero functions in `L²(π)`,
  no reversibility), `‖φ‖_{π⁻¹}` is `piInvNorm π φ`, ergodicity is `IsErgodic` (primitivity). -/
theorem _root_.solution {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : FiniteTD.Markov.IsStochastic M)
    (hErg : IsErgodic M) (π : Fin n → ℝ) (hπ : FiniteTD.Markov.IsStationaryDist M π)
    (φ : Fin n → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∑ x, φ x = 1)
    (T : ℕ) (f : Fin (T + 1) → Fin n → ℝ) (hf : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (μ₀ : ℝ) (hmean : ∀ s, piMean π (f s) = μ₀)
    (k : ℕ) (i : Fin (k + 1) → Fin (T + 1)) (hi : StrictMono i) :
    FiniteTD.Markov.pathExp φ M T (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) ≤
      piInvNorm π φ * Real.sqrt μ₀ *
        ∏ j : Fin k, (μ₀ + specNorm M π ^ ((i j.succ : ℕ) - (i j.castSucc : ℕ)) * (1 - μ₀)) ∧
    FiniteTD.Markov.pathExp π M T (fun w => ∏ j : Fin (k + 1), f (i j) (w (i j))) ≤
      μ₀ * ∏ j : Fin k, (μ₀ + specNorm M π ^ ((i j.succ : ℕ) - (i j.castSucc : ℕ)) * (1 - μ₀)) := @ProdMomentConc.Supplement.markov_theorem_5_1 n M hM hErg π hπ φ hφ0 hφ1 T f hf μ₀ hmean k i hi

end ProdMomentConc.Supplement

#print axioms solution
