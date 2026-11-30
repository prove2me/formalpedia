-- Prove2me | solution 1 for SampQueryLB.WarmSLC.borwein_erdelyi_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T19:04:01.303131+00:00
-- url     : https://prove2.me/submissions/a2e215fe-a263-435f-9403-7ac8a314c54f

import Mathlib

/-!
This file is assembled from the modules
  P2M.SampQueryLB.BE.ExpSum
  P2M.SampQueryLB.BE.Interp
  P2M.SampQueryLB.BE.Cheb
  P2M.SampQueryLB.BE.Main
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.BE.ExpSum ====================

section

/-!
# Real exponential sums: zeros and signs

Tools for the endpoint inequality of P. Borwein and T. Erdelyi, *Upper bounds for the derivative
of exponential sums*, Proc. Amer. Math. Soc. 123 (1995), 1481-1486, Theorem 1.

An exponential sum is `f(t) = Σ_{μ ∈ S} c(μ) e^{μ t}` with a finite set `S` of real exponents.

* `card_zeros_lt`: a sum with a nonzero coefficient has fewer distinct real zeros than terms
  (induction on the number of terms with Rolle's theorem, applied to `e^{-a t} f(t)`).
* `sign_structure`: a sum with `|S| - 1` distinct zeros has coefficients of alternating signs in
  the order of the exponents, and to the left of its zeros it has the sign of the coefficient of
  the least exponent (Descartes' rule of signs in the extremal case).
-/

open Filter

namespace SampQueryLB.Dev.BE

/-- The exponential sum with exponents `S` and coefficients `c`. -/
noncomputable def esum (S : Finset ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ μ ∈ S, c μ * Real.exp (μ * t)

lemma hasDerivAt_esum (S : Finset ℝ) (c : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (esum S c) (esum S (fun μ => μ * c μ) t) t := by
  have h : ∀ μ ∈ S, HasDerivAt (fun x : ℝ => c μ * Real.exp (μ * x))
      (μ * c μ * Real.exp (μ * t)) t := by
    intro μ _
    have h1 : HasDerivAt (fun x : ℝ => μ * x) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    have h2 := (h1.exp).const_mul (c μ)
    have e : c μ * (Real.exp (μ * t) * μ) = μ * c μ * Real.exp (μ * t) := by ring
    rw [e] at h2
    exact h2
  have hs := HasDerivAt.fun_sum h
  exact hs

lemma continuous_esum (S : Finset ℝ) (c : ℝ → ℝ) : Continuous (esum S c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_esum S c t).continuousAt

lemma esum_insert {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) (c : ℝ → ℝ) (t : ℝ) :
    esum (insert a S) c t = c a * Real.exp (a * t) + esum S c t := by
  unfold esum
  rw [Finset.sum_insert ha]

lemma esum_congr {S : Finset ℝ} {c c' : ℝ → ℝ} (h : ∀ μ ∈ S, c μ = c' μ) (t : ℝ) :
    esum S c t = esum S c' t :=
  Finset.sum_congr rfl fun μ hμ => by rw [h μ hμ]

/-- The derivative of `e^{-a t} f(t)`. -/
lemma hasDerivAt_twist (S : Finset ℝ) (c : ℝ → ℝ) (a t : ℝ) :
    HasDerivAt (fun x => Real.exp (-(a * x)) * esum S c x)
      (Real.exp (-(a * t)) * esum S (fun μ => (μ - a) * c μ) t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(a * x)) (-a) t := by
    have h := (hasDerivAt_id t).const_mul (-a)
    have e : (fun y : ℝ => -a * id y) = fun x => -(a * x) := by
      funext x
      simp
    rw [e, mul_one] at h
    exact h
  have h2 := (h1.exp).mul (hasDerivAt_esum S c t)
  have e : Real.exp (-(a * t)) * -a * esum S c t +
      Real.exp (-(a * t)) * esum S (fun μ => μ * c μ) t =
      Real.exp (-(a * t)) * esum S (fun μ => (μ - a) * c μ) t := by
    have e1 : esum S (fun μ => (μ - a) * c μ) t =
        esum S (fun μ => μ * c μ) t - a * esum S c t := by
      unfold esum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      ring
    rw [e1]
    ring
  rw [e] at h2
  exact h2

/-! ## Rolle's theorem for finitely many zeros -/

/-- Between the points of a finite set of zeros of a differentiable function there are zeros of
the derivative, one fewer in number. -/
theorem rolle_finset {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (Z : Finset ℝ) :
    (∀ z ∈ Z, f z = 0) → Z.Nonempty →
      ∃ Z' : Finset ℝ, Z'.card + 1 = Z.card ∧ (∀ w ∈ Z', f' w = 0) ∧
        (∀ w ∈ Z', ∃ z ∈ Z, z < w) ∧ (∀ w ∈ Z', ∃ z ∈ Z, w < z) := by
  classical
  refine Finset.induction_on_max Z (fun _ h => absurd h Finset.not_nonempty_empty) ?_
  intro a Z0 ha ih hz _
  have haZ : a ∉ Z0 := fun h => lt_irrefl a (ha a h)
  by_cases h0 : Z0.Nonempty
  · obtain ⟨Z0', hcard, hder, hlo, hhi⟩ := ih (fun z hzm => hz z (Finset.mem_insert_of_mem hzm)) h0
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Z0.max' h0 := ⟨_, rfl⟩
    have hmZ : m ∈ Z0 := by
      rw [hm]
      exact Finset.max'_mem Z0 h0
    have hma : m < a := ha m hmZ
    have hfm : f m = 0 := hz m (Finset.mem_insert_of_mem hmZ)
    have hfa : f a = 0 := hz a (Finset.mem_insert_self a Z0)
    have hcont : ContinuousOn f (Set.Icc m a) := fun x _ => (hf x).continuousAt.continuousWithinAt
    obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero hma hcont (by rw [hfm, hfa])
      (fun x _ => hf x)
    have hwZ : w ∉ Z0' := by
      intro hmem
      obtain ⟨z, hzZ, hwz⟩ := hhi w hmem
      have hzm : z ≤ m := by
        rw [hm]
        exact Finset.le_max' Z0 z hzZ
      exact lt_irrefl w (lt_of_lt_of_le hwz (le_trans hzm hw.1.le))
    refine ⟨insert w Z0', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwZ, Finset.card_insert_of_notMem haZ, hcard]
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact hw0
      · exact hder x h
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact ⟨m, Finset.mem_insert_of_mem hmZ, hw.1⟩
      · obtain ⟨z, hzZ, hzx⟩ := hlo x h
        exact ⟨z, Finset.mem_insert_of_mem hzZ, hzx⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact ⟨a, Finset.mem_insert_self a Z0, hw.2⟩
      · obtain ⟨z, hzZ, hzx⟩ := hhi x h
        exact ⟨z, Finset.mem_insert_of_mem hzZ, hzx⟩
  · have hZ0 : Z0 = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
    refine ⟨∅, ?_, fun w hw => absurd hw (Finset.notMem_empty w),
      fun w hw => absurd hw (Finset.notMem_empty w),
      fun w hw => absurd hw (Finset.notMem_empty w)⟩
    rw [hZ0]
    simp

/-! ## The number of zeros -/

/-- The zeros of the twisted derivative are zeros of a sum with one term fewer. -/
lemma esum_erase_coeff {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) (c : ℝ → ℝ) (t : ℝ) :
    esum (insert a S) (fun μ => (μ - a) * c μ) t = esum S (fun μ => (μ - a) * c μ) t := by
  rw [esum_insert ha]
  simp

/-- **A nonzero exponential sum has fewer distinct zeros than terms.** -/
theorem card_zeros_lt (S : Finset ℝ) :
    ∀ (c : ℝ → ℝ) (Z : Finset ℝ), (∃ μ ∈ S, c μ ≠ 0) → (∀ z ∈ Z, esum S c z = 0) →
      Z.card < S.card := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rintro c Z ⟨μ, hμ, -⟩ _
    exact absurd hμ (Finset.notMem_empty μ)
  · intro a S0 ha ih c Z hc hZ
    rw [Finset.card_insert_of_notMem ha]
    by_cases h0 : ∃ μ ∈ S0, c μ ≠ 0
    · by_cases hne : Z.Nonempty
      · have hF : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
            (Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x) x := fun x =>
          hasDerivAt_twist (insert a S0) c a x
        obtain ⟨Z', hcard, hder, -, -⟩ := rolle_finset hF Z
          (fun z hz => by
            show Real.exp (-(a * z)) * esum (insert a S0) c z = 0
            rw [hZ z hz, mul_zero]) hne
        have hZ' : ∀ w ∈ Z', esum S0 (fun μ => (μ - a) * c μ) w = 0 := by
          intro w hw
          have h1 := hder w hw
          rw [esum_erase_coeff ha] at h1
          exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
        have hc1 : ∃ μ ∈ S0, (μ - a) * c μ ≠ 0 := by
          obtain ⟨μ, hμ, hcμ⟩ := h0
          refine ⟨μ, hμ, mul_ne_zero (sub_ne_zero.2 fun h => ha ?_) hcμ⟩
          rw [← h]
          exact hμ
        have h2 := ih (fun μ => (μ - a) * c μ) Z' hc1 hZ'
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp
    · have hall : ∀ μ ∈ S0, c μ = 0 := fun μ hμ => by
        by_contra h
        exact h0 ⟨μ, hμ, h⟩
      have hca : c a ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := hc
        rcases Finset.mem_insert.1 hμ with h | h
        · rw [← h]
          exact hcμ
        · exact absurd (hall μ h) hcμ
      have hZe : Z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
        have h1 := hZ z hz
        rw [esum_insert ha] at h1
        have h2 : esum S0 c z = 0 := by
          unfold esum
          exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
        rw [h2, add_zero] at h1
        exact (mul_ne_zero hca (Real.exp_pos _).ne') h1
      rw [hZe]
      simp

/-! ## The extremal case -/

/-- The twisted sum tends to the coefficient of the least exponent at `-∞`. -/
lemma tendsto_twist {S0 : Finset ℝ} {a : ℝ} (ha : ∀ x ∈ S0, a < x) (c : ℝ → ℝ) :
    Tendsto (fun t => Real.exp (-(a * t)) * esum (insert a S0) c t) atBot (nhds (c a)) := by
  have haS : a ∉ S0 := fun h => lt_irrefl a (ha a h)
  have e : (fun t => Real.exp (-(a * t)) * esum (insert a S0) c t) =
      fun t => c a + ∑ μ ∈ S0, c μ * Real.exp ((μ - a) * t) := by
    funext t
    rw [esum_insert haS]
    unfold esum
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_comm, mul_assoc, ← Real.exp_add]
      have : a * t + -(a * t) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_comm, mul_assoc, ← Real.exp_add]
      congr 2
      ring
  rw [e]
  have hsum : Tendsto (fun t => ∑ μ ∈ S0, c μ * Real.exp ((μ - a) * t)) atBot
      (nhds (∑ μ ∈ S0, c μ * 0)) := by
    refine tendsto_finset_sum S0 fun μ hμ => ?_
    have hpos : 0 < μ - a := sub_pos.2 (ha μ hμ)
    have h1 : Tendsto (fun t : ℝ => (μ - a) * t) atBot atBot :=
      Tendsto.const_mul_atBot hpos tendsto_id
    exact (Real.tendsto_exp_atBot.comp h1).const_mul (c μ)
  have h := tendsto_const_nhds (x := c a) (f := atBot (α := ℝ)) |>.add hsum
  simpa using h

/-- **The extremal case of Descartes' rule.** A sum with `|S| - 1` distinct zeros has
coefficients of alternating signs, and to the left of the zeros it has the sign of the
coefficient of the least exponent. -/
theorem sign_structure (S : Finset ℝ) :
    ∀ (c : ℝ → ℝ) (Z : Finset ℝ), (∃ μ ∈ S, c μ ≠ 0) → (∀ z ∈ Z, esum S c z = 0) →
      Z.card + 1 = S.card →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        (∀ μ ∈ S, 0 < ε * (-1) ^ (S.filter (fun ν => ν < μ)).card * c μ) ∧
        (∀ t, (∀ z ∈ Z, t < z) → 0 < ε * esum S c t) := by
  classical
  refine Finset.induction_on_min S ?_ ?_
  · rintro c Z ⟨μ, hμ, -⟩ _ _
    exact absurd hμ (Finset.notMem_empty μ)
  · intro a S0 ha ih c Z hc hZ hcard
    have haS : a ∉ S0 := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem haS] at hcard
    have hZcard : Z.card = S0.card := by omega
    have hfa : (Finset.filter (fun ν => ν < a) (insert a S0)).card = 0 := by
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun ν hν => ?_
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hν
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h] at hlt
        exact lt_irrefl a hlt
      · exact lt_irrefl a (lt_trans (ha ν h) hlt)
    by_cases hS0 : S0.Nonempty
    · have hZne : Z.Nonempty := by
        rw [← Finset.card_pos, hZcard]
        exact Finset.card_pos.2 hS0
      -- some coefficient above `a` is nonzero
      have h0 : ∃ μ ∈ S0, c μ ≠ 0 := by
        by_contra hno
        have hall : ∀ μ ∈ S0, c μ = 0 := fun μ hμ => by
          by_contra h
          exact hno ⟨μ, hμ, h⟩
        have hca : c a ≠ 0 := by
          obtain ⟨μ, hμ, hcμ⟩ := hc
          rcases Finset.mem_insert.1 hμ with h | h
          · rw [← h]
            exact hcμ
          · exact absurd (hall μ h) hcμ
        obtain ⟨z, hz⟩ := hZne
        have h1 := hZ z hz
        rw [esum_insert haS] at h1
        have h2 : esum S0 c z = 0 := by
          unfold esum
          exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
        rw [h2, add_zero] at h1
        exact (mul_ne_zero hca (Real.exp_pos _).ne') h1
      have hF : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
          (Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x) x := fun x =>
        hasDerivAt_twist (insert a S0) c a x
      obtain ⟨Z', hcard', hder, hlo, -⟩ := rolle_finset hF Z
        (fun z hz => by
          show Real.exp (-(a * z)) * esum (insert a S0) c z = 0
          rw [hZ z hz, mul_zero]) hZne
      have hZ' : ∀ w ∈ Z', esum S0 (fun μ => (μ - a) * c μ) w = 0 := by
        intro w hw
        have h1 := hder w hw
        rw [esum_erase_coeff haS] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
      have hc1 : ∃ μ ∈ S0, (μ - a) * c μ ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := h0
        exact ⟨μ, hμ, mul_ne_zero (sub_pos.2 (ha μ hμ)).ne' hcμ⟩
      obtain ⟨ε1, hε1, hsign1, hleft1⟩ := ih (fun μ => (μ - a) * c μ) Z' hc1 hZ' (by omega)
      have hε1sq : ε1 * ε1 = 1 := by
        rcases hε1 with h | h <;> rw [h] <;> norm_num
      -- the sign of the sum to the left of its zeros
      have hleft : ∀ t, (∀ z ∈ Z, t < z) → 0 < -ε1 * esum (insert a S0) c t := by
        intro t ht
        obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, z1 = Z.min' hZne := ⟨_, rfl⟩
        have hz1Z : z1 ∈ Z := by
          rw [hz1]
          exact Finset.min'_mem Z hZne
        have htz : t < z1 := ht z1 hz1Z
        have hcont : ContinuousOn (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
            (Set.Icc t z1) := fun x _ => (hF x).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
          (fun x => Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x)
          htz hcont (fun x _ => hF x)
        have hξlt : ∀ w ∈ Z', ξ < w := by
          intro w hw
          obtain ⟨z, hzZ, hzw⟩ := hlo w hw
          have hz1z : z1 ≤ z := by
            rw [hz1]
            exact Finset.min'_le Z z hzZ
          exact lt_of_lt_of_le hξ.2 (le_trans hz1z hzw.le)
        have hpos := hleft1 ξ hξlt
        rw [esum_erase_coeff haS] at hslope
        have hzero : esum (insert a S0) c z1 = 0 := hZ z1 hz1Z
        simp only [hzero, mul_zero, zero_sub] at hslope
        have hexpξ := Real.exp_pos (-(a * ξ))
        have hexpt := Real.exp_pos (-(a * t))
        have hzt : 0 < z1 - t := sub_pos.2 htz
        -- `ε1 * F'(ξ) > 0` and `F'(ξ) = -F(t) / (z1 - t)`
        have h1 : 0 < ε1 * (Real.exp (-(a * ξ)) * esum S0 (fun μ => (μ - a) * c μ) ξ) := by
          have e : ε1 * (Real.exp (-(a * ξ)) * esum S0 (fun μ => (μ - a) * c μ) ξ) =
              Real.exp (-(a * ξ)) * (ε1 * esum S0 (fun μ => (μ - a) * c μ) ξ) := by ring
          rw [e]
          exact mul_pos hexpξ hpos
        rw [hslope] at h1
        have h2 : 0 < ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) := by
          have e : ε1 * (-(Real.exp (-(a * t)) * esum (insert a S0) c t) / (z1 - t)) =
              ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) / (z1 - t) := by ring
          rw [e] at h1
          exact (div_pos_iff_of_pos_right hzt).1 h1
        have e2 : ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) =
            Real.exp (-(a * t)) * (-ε1 * esum (insert a S0) c t) := by ring
        rw [e2] at h2
        exact (pos_iff_pos_of_mul_pos h2).1 hexpt
      -- the coefficient of the least exponent
      have hca0 : c a ≠ 0 := by
        intro hca
        have hZ0 : ∀ z ∈ Z, esum S0 c z = 0 := by
          intro z hz
          have h1 := hZ z hz
          rw [esum_insert haS, hca, zero_mul, zero_add] at h1
          exact h1
        have h1 := card_zeros_lt S0 c Z h0 hZ0
        omega
      have hca : 0 < -ε1 * c a := by
        have hlim := (tendsto_twist ha c).const_mul (-ε1)
        obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, z1 = Z.min' hZne := ⟨_, rfl⟩
        have hev : ∀ᶠ t in atBot,
            0 ≤ -ε1 * (Real.exp (-(a * t)) * esum (insert a S0) c t) := by
          filter_upwards [eventually_lt_atBot z1] with t ht
          have h1 := hleft t fun z hz => lt_of_lt_of_le ht (by
            rw [hz1]
            exact Finset.min'_le Z z hz)
          have e : -ε1 * (Real.exp (-(a * t)) * esum (insert a S0) c t) =
              Real.exp (-(a * t)) * (-ε1 * esum (insert a S0) c t) := by ring
          rw [e]
          exact (mul_pos (Real.exp_pos _) h1).le
        have hge : 0 ≤ -ε1 * c a := ge_of_tendsto hlim hev
        refine lt_of_le_of_ne hge fun h => ?_
        have hε1ne : ε1 ≠ 0 := by
          rcases hε1 with h' | h' <;> rw [h'] <;> norm_num
        rcases mul_eq_zero.1 h.symm with h' | h'
        · exact hε1ne (neg_eq_zero.1 h')
        · exact hca0 h'
      refine ⟨-ε1, ?_, ?_, hleft⟩
      · rcases hε1 with h | h
        · right
          rw [h]
        · left
          rw [h]
          norm_num
      · intro μ hμ
        rcases Finset.mem_insert.1 hμ with h | h
        · rw [h, hfa, pow_zero, mul_one]
          exact hca
        · have hfμ : (Finset.filter (fun ν => ν < μ) (insert a S0)).card =
              (Finset.filter (fun ν => ν < μ) S0).card + 1 := by
            rw [Finset.filter_insert, if_pos (ha μ h)]
            exact Finset.card_insert_of_notMem fun hmem => haS (Finset.mem_filter.1 hmem).1
          rw [hfμ, pow_succ]
          have h1 := hsign1 μ h
          have hpos : 0 < μ - a := sub_pos.2 (ha μ h)
          have e : ε1 * (-1) ^ (Finset.filter (fun ν => ν < μ) S0).card * ((μ - a) * c μ) =
              (μ - a) * (-ε1 * ((-1) ^ (Finset.filter (fun ν => ν < μ) S0).card * -1) * c μ) := by
            ring
          rw [e] at h1
          exact (pos_iff_pos_of_mul_pos h1).1 hpos
    · -- a single term
      have hS0e : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS0
      have hZe : Z = ∅ := by
        rw [← Finset.card_eq_zero, hZcard, hS0e]
        rfl
      have hca : c a ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := hc
        rw [hS0e] at hμ
        rw [Finset.mem_insert] at hμ
        rcases hμ with h | h
        · rw [← h]
          exact hcμ
        · exact absurd h (Finset.notMem_empty μ)
      have hval : ∀ t, esum (insert a S0) c t = c a * Real.exp (a * t) := by
        intro t
        rw [esum_insert haS, hS0e]
        unfold esum
        simp
      rcases lt_or_gt_of_ne hca with hneg | hpos
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
        · intro μ hμ
          rw [hS0e] at hμ
          have hμa : μ = a := by simpa using hμ
          rw [hμa, hfa, pow_zero, mul_one]
          linarith
        · intro t _
          rw [hval]
          have := mul_pos (neg_pos.2 hneg) (Real.exp_pos (a * t))
          linarith
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩
        · intro μ hμ
          rw [hS0e] at hμ
          have hμa : μ = a := by simpa using hμ
          rw [hμa, hfa, pow_zero, mul_one, one_mul]
          exact hpos
        · intro t _
          rw [hval, one_mul]
          exact mul_pos hpos (Real.exp_pos _)

end SampQueryLB.Dev.BE

end

-- ==================== P2M.SampQueryLB.BE.Interp ====================

section

/-!
# Interpolation by exponential sums and the comparison of systems

Tools for the endpoint inequality of P. Borwein and T. Erdelyi, *Upper bounds for the derivative
of exponential sums*, Proc. Amer. Math. Soc. 123 (1995), 1481-1486, Theorem 1.

Fix nodes `s_0 < ... < s_r` and a set `S` of `r + 1` exponents containing `0`. Let `U` be an
exponential sum with exponents in `S` and `U(s_k) = (-1)^k`.

* `exists_interp`: such a `U` exists (the evaluation at the nodes is injective by the bound on
  the number of zeros).
* `deriv_le_of_interp`: every sum `g` with exponents in `S` and `|g(s_k)| ≤ M` satisfies
  `|g'(s_0)| ≤ M |U'(s_0)|`.
* `move_compare`: if one exponent of `S` is replaced by a smaller one, `|U'(s_0)|` does not
  decrease.
* `chain`: hence `|U'(s_0)| ≤ |W'(s_0)|` for the interpolant `W` of a set of exponents `Gam` lying
  below the exponents of `S` that are not in `Gam`.
-/

open Filter

namespace SampQueryLB.Dev.BE

variable {r : ℕ}

/-! ## Zeros between alternation points -/

theorem alt_zeros {f : ℝ → ℝ} (hf : Continuous f) (s : Fin (r + 1) → ℝ) (hs : StrictMono s)
    (hsign : ∀ k : Fin (r + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * f (s k)) :
    ∃ Z : Finset ℝ, Z.card = r ∧ (∀ z ∈ Z, f z = 0) ∧ (∀ z ∈ Z, s 0 < z) ∧
      (∀ z ∈ Z, z < s (Fin.last r)) := by
  classical
  have hex : ∀ j : Fin r, ∃ z, s j.castSucc < z ∧ z < s j.succ ∧ f z = 0 := by
    intro j
    have hlt : s j.castSucc < s j.succ := hs (Fin.lt_def.2 (by
      rw [Fin.coe_castSucc, Fin.val_succ]
      omega))
    have h1 : 0 < (-1 : ℝ) ^ (j : ℕ) * f (s j.castSucc) := by
      have h := hsign j.castSucc
      rw [Fin.coe_castSucc] at h
      exact h
    have h2 : (-1 : ℝ) ^ (j : ℕ) * f (s j.succ) < 0 := by
      have h := hsign j.succ
      rw [Fin.val_succ, pow_succ] at h
      linarith
    have hphi : ContinuousOn (fun t => (-1 : ℝ) ^ (j : ℕ) * f t)
        (Set.Icc (s j.castSucc) (s j.succ)) := (continuous_const.mul hf).continuousOn
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hlt.le hphi ⟨h2.le, h1.le⟩
    have hfz : f z = 0 := by
      rcases mul_eq_zero.1 hz0 with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact h
    refine ⟨z, lt_of_le_of_ne hz.1 fun h => ?_, lt_of_le_of_ne hz.2 fun h => ?_, hfz⟩
    · rw [h, hfz, mul_zero] at h1
      exact lt_irrefl _ h1
    · rw [← h, hfz, mul_zero] at h2
      exact lt_irrefl _ h2
  choose z hz1 hz2 hz0 using hex
  have hmono : StrictMono z := by
    intro i j hij
    have hle : s i.succ ≤ s j.castSucc := hs.monotone (Fin.le_def.2 (by
      rw [Fin.val_succ, Fin.coe_castSucc]
      have := Fin.lt_def.1 hij
      omega))
    exact lt_of_lt_of_le (hz2 i) (le_trans hle (hz1 j).le)
  refine ⟨Finset.univ.image z, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact hz0 j
  · intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact lt_of_le_of_lt (hs.monotone (Fin.zero_le _)) (hz1 j)
  · intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact lt_of_lt_of_le (hz2 j) (hs.monotone (Fin.le_last _))

/-! ## Interpolation -/

/-- **Interpolation at `r + 1` nodes by a sum with `r + 1` exponents.** -/
theorem exists_interp (S : Finset ℝ) (hS : S.card = r + 1) (s : Fin (r + 1) → ℝ)
    (hs : Function.Injective s) (d : Fin (r + 1) → ℝ) :
    ∃ c : ℝ → ℝ, ∀ k, esum S c (s k) = d k := by
  classical
  let L : (S → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) :=
    { toFun := fun c k => ∑ μ : S, c μ * Real.exp ((μ : ℝ) * s k)
      map_add' := fun c c' => by
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hext : ∀ (c : S → ℝ) (t : ℝ),
      esum S (fun x => if h : x ∈ S then c ⟨x, h⟩ else 0) t =
        ∑ μ : S, c μ * Real.exp ((μ : ℝ) * t) := by
    intro c t
    unfold esum
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun μ _ => ?_
    show (if h : (μ : ℝ) ∈ S then c ⟨(μ : ℝ), h⟩ else 0) * Real.exp ((μ : ℝ) * t) =
      c μ * Real.exp ((μ : ℝ) * t)
    rw [dif_pos μ.2]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    obtain ⟨μ, hμ⟩ : ∃ μ : S, c μ ≠ 0 := by
      by_contra hno
      apply hne
      funext μ
      by_contra h
      exact hno ⟨μ, h⟩
    have hz : ∀ z ∈ Finset.univ.image s,
        esum S (fun x => if h : x ∈ S then c ⟨x, h⟩ else 0) z = 0 := by
      intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hext]
      exact congrFun hc k
    have hlt := card_zeros_lt S _ (Finset.univ.image s)
      ⟨μ.1, μ.2, by rw [dif_pos μ.2]; exact hμ⟩ hz
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin, hS] at hlt
    exact lt_irrefl _ hlt
  have hfin : Module.finrank ℝ (S → ℝ) = Module.finrank ℝ (Fin (r + 1) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_fin, hS]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  obtain ⟨c, hc⟩ := hsurj d
  refine ⟨fun x => if h : x ∈ S then c ⟨x, h⟩ else 0, fun k => ?_⟩
  rw [hext]
  exact congrFun hc k

/-! ## Auxiliary identities -/

lemma esum_erase_zero {S : Finset ℝ} (_h0 : (0 : ℝ) ∈ S) (f : ℝ → ℝ) (t : ℝ) :
    esum S (fun μ => μ * f μ) t = esum (S.erase 0) (fun μ => μ * f μ) t := by
  classical
  unfold esum
  rw [Finset.sum_erase]
  simp

lemma esum_extend {S R : Finset ℝ} (hSR : S ⊆ R) (f : ℝ → ℝ) (t : ℝ) :
    esum R (fun μ => if μ ∈ S then f μ else 0) t = esum S f t := by
  classical
  unfold esum
  refine Eq.trans (Finset.sum_subset hSR fun μ _ hμ => ?_).symm
    (Finset.sum_congr rfl fun μ hμ => ?_)
  · simp only [if_neg hμ, zero_mul]
  · simp only [if_pos hμ]

/-- A function positive to the left of a zero has a nonpositive derivative there. -/
lemma deriv_nonpos_of_pos_left {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) (ha : f a = 0)
    (hpos : ∀ t, t < a → 0 < f t) : f' ≤ 0 := by
  have h1 : Tendsto (slope f a) (nhdsWithin a (Set.Iio a)) (nhds f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono a fun t (ht : t < a) => ne_of_lt ht)
  refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun t (ht : t < a) => ?_)
  rw [slope_def_field, ha, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (sub_neg.2 ht).le

/-! ## The signs of an interpolant -/

/-- The interpolant of the alternating data has `r` zeros to the right of the first node, and
its coefficients alternate in sign, the coefficient of the least exponent being positive. -/
theorem interp_sign (S : Finset ℝ) (hS : S.card = r + 1) (s : Fin (r + 1) → ℝ)
    (hs : StrictMono s) (u : ℝ → ℝ) (hu : ∀ k, esum S u (s k) = (-1) ^ (k : ℕ)) :
    ∃ Z : Finset ℝ, Z.card = r ∧ (∀ z ∈ Z, esum S u z = 0) ∧ (∀ z ∈ Z, s 0 < z) ∧
      (∀ μ ∈ S, 0 < (-1 : ℝ) ^ (S.filter (fun ν => ν < μ)).card * u μ) := by
  classical
  have hsq : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]
    norm_num
  have hsign : ∀ k : Fin (r + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * esum S u (s k) := fun k => by
    rw [hu k, hsq]
    exact one_pos
  obtain ⟨Z, hZc, hZ0, hZlo, -⟩ := alt_zeros (continuous_esum S u) s hs hsign
  have hne : ∃ μ ∈ S, u μ ≠ 0 := by
    by_contra hno
    have hall : ∀ μ ∈ S, u μ = 0 := fun μ hμ => by
      by_contra h
      exact hno ⟨μ, hμ, h⟩
    have h1 := hu 0
    have h2 : esum S u (s 0) = 0 := by
      unfold esum
      exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
    rw [h2] at h1
    simp at h1
  obtain ⟨ε, hε, hcoef, hleft⟩ := sign_structure S u Z hne hZ0 (by omega)
  have h1 := hleft (s 0) hZlo
  rw [hu 0] at h1
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · rw [h] at h1
      simp at h1
      linarith
  refine ⟨Z, hZc, hZ0, hZlo, fun μ hμ => ?_⟩
  have h2 := hcoef μ hμ
  rw [hε1, one_mul] at h2
  exact h2

/-- **The derivative of the interpolant at the first node is negative.** -/
theorem interp_deriv_neg (S : Finset ℝ) (hS : S.card = r + 1) (h0 : (0 : ℝ) ∈ S) (hr : 1 ≤ r)
    (s : Fin (r + 1) → ℝ) (hs : StrictMono s) (u : ℝ → ℝ)
    (hu : ∀ k, esum S u (s k) = (-1) ^ (k : ℕ)) :
    esum S (fun μ => μ * u μ) (s 0) < 0 := by
  classical
  obtain ⟨Z, hZc, hZ0, hZlo, -⟩ := interp_sign S hS s hs u hu
  have hZne : Z.Nonempty := by
    rw [← Finset.card_pos, hZc]
    omega
  obtain ⟨Z', hc', hd', hlo', -⟩ := rolle_finset (fun x => hasDerivAt_esum S u x) Z hZ0 hZne
  have hzeros : ∀ w ∈ Z', esum (S.erase 0) (fun μ => μ * u μ) w = 0 := fun w hw => by
    rw [← esum_erase_zero h0]
    exact hd' w hw
  have hcardS : (S.erase 0).card = r := by
    rw [Finset.card_erase_of_mem h0, hS]
    rfl
  have hne : ∃ μ ∈ S.erase 0, μ * u μ ≠ 0 := by
    by_contra hno
    have hall : ∀ μ ∈ S.erase 0, u μ = 0 := fun μ hμ => by
      by_contra h
      exact hno ⟨μ, hμ, mul_ne_zero (Finset.ne_of_mem_erase hμ) h⟩
    have hconst : ∀ t, esum S u t = u 0 := by
      intro t
      have e := esum_insert (Finset.notMem_erase (0 : ℝ) S) u t
      rw [Finset.insert_erase h0] at e
      have h2 : esum (S.erase 0) u t = 0 := by
        unfold esum
        exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
      rw [e, h2]
      simp
    have h1 := hu 0
    have h2 := hu ⟨1, by omega⟩
    rw [hconst] at h1 h2
    simp at h1 h2
    linarith
  obtain ⟨ε, hε, -, hleft⟩ := sign_structure (S.erase 0) (fun μ => μ * u μ) Z' hne hzeros
    (by omega)
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, z1 = Z.min' hZne := ⟨_, rfl⟩
  have hz1Z : z1 ∈ Z := by
    rw [hz1]
    exact Finset.min'_mem Z hZne
  have hlt : s 0 < z1 := hZlo z1 hz1Z
  have hbelow : ∀ t, t ≤ z1 → ∀ w ∈ Z', t < w := by
    intro t ht w hw
    obtain ⟨z, hz, hzw⟩ := hlo' w hw
    have hz1z : z1 ≤ z := by
      rw [hz1]
      exact Finset.min'_le Z z hz
    exact lt_of_le_of_lt (le_trans ht hz1z) hzw
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (esum S u)
    (esum S (fun μ => μ * u μ)) hlt (continuous_esum S u).continuousOn
    (fun x _ => hasDerivAt_esum S u x)
  have h1 := hleft ξ (hbelow ξ hξ.2.le)
  rw [← esum_erase_zero h0, hslope, hZ0 z1 hz1Z, hu 0] at h1
  have hneg : (0 - (-1 : ℝ) ^ ((0 : Fin (r + 1)) : ℕ)) / (z1 - s 0) < 0 := by
    have hpos : 0 < z1 - s 0 := sub_pos.2 hlt
    have e : (0 - (-1 : ℝ) ^ ((0 : Fin (r + 1)) : ℕ)) = -1 := by simp
    rw [e]
    exact div_neg_of_neg_of_pos (by norm_num) hpos
  have hεneg : ε = -1 := by
    rcases hε with h | h
    · rw [h, one_mul] at h1
      exact absurd h1 (not_lt.2 hneg.le)
    · exact h
  have h2 := hleft (s 0) (hbelow (s 0) hlt.le)
  rw [hεneg, ← esum_erase_zero h0] at h2
  linarith

/-! ## Comparison within one system -/

/-- **The interpolant is extremal for the derivative at the first node.** -/
theorem deriv_le_of_interp (S : Finset ℝ) (hS : S.card = r + 1) (h0 : (0 : ℝ) ∈ S) (hr : 1 ≤ r)
    (s : Fin (r + 1) → ℝ) (hs : StrictMono s) (u : ℝ → ℝ)
    (hu : ∀ k, esum S u (s k) = (-1) ^ (k : ℕ)) (c : ℝ → ℝ) {M : ℝ} (hM : 0 < M)
    (hc : ∀ k, |esum S c (s k)| ≤ M) :
    |esum S (fun μ => μ * c μ) (s 0)| ≤ M * |esum S (fun μ => μ * u μ) (s 0)| := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = esum S (fun μ => μ * c μ) (s 0) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = esum S (fun μ => μ * u μ) (s 0) := ⟨_, rfl⟩
  rw [← hG, ← hD] at hcon
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, abs_zero] at hcon
    exact absurd hcon (not_lt.2 (mul_nonneg hM.le (abs_nonneg _)))
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = M * D / G := ⟨_, rfl⟩
  have hθ1 : |θ| < 1 := by
    rw [hθ, abs_div, abs_mul, abs_of_pos hM, div_lt_one (abs_pos.2 hG0)]
    exact hcon
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ, e = fun μ => M * u μ - θ * c μ := ⟨_, rfl⟩
  have hval : ∀ t, esum S e t = M * esum S u t - θ * esum S c t := by
    intro t
    rw [he]
    unfold esum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hder : ∀ t, esum S (fun μ => μ * e μ) t =
      M * esum S (fun μ => μ * u μ) t - θ * esum S (fun μ => μ * c μ) t := by
    intro t
    rw [he]
    unfold esum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hder0 : esum S (fun μ => μ * e μ) (s 0) = 0 := by
    rw [hder, ← hG, ← hD, hθ]
    field_simp
    ring
  have hsq : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]
    norm_num
  have hsign : ∀ k : Fin (r + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * esum S e (s k) := by
    intro k
    rw [hval, hu k]
    have hb : |θ * ((-1 : ℝ) ^ (k : ℕ) * esum S c (s k))| < M := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |θ| * |esum S c (s k)| ≤ |θ| * M := mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
        _ < 1 * M := mul_lt_mul_of_pos_right hθ1 hM
        _ = M := one_mul M
    have h1 := (abs_lt.1 hb).2
    have e1 : (-1 : ℝ) ^ (k : ℕ) * (M * (-1) ^ (k : ℕ) - θ * esum S c (s k)) =
        M * ((-1 : ℝ) ^ (k : ℕ) * (-1) ^ (k : ℕ)) - θ * ((-1 : ℝ) ^ (k : ℕ) * esum S c (s k)) := by
      ring
    rw [e1, hsq, mul_one]
    linarith
  obtain ⟨Z, hZc, hZ0, hZlo, -⟩ := alt_zeros (continuous_esum S e) s hs hsign
  have hZne : Z.Nonempty := by
    rw [← Finset.card_pos, hZc]
    omega
  obtain ⟨Z', hc', hd', hlo', -⟩ := rolle_finset (fun x => hasDerivAt_esum S e x) Z hZ0 hZne
  have hα : s 0 ∉ Z' := by
    intro hmem
    obtain ⟨z, hz, hzw⟩ := hlo' _ hmem
    exact lt_irrefl _ (lt_trans (hZlo z hz) hzw)
  have hzeros : ∀ w ∈ insert (s 0) Z', esum (S.erase 0) (fun μ => μ * e μ) w = 0 := by
    intro w hw
    rw [← esum_erase_zero h0]
    rcases Finset.mem_insert.1 hw with h | h
    · rw [h]
      exact hder0
    · exact hd' w h
  have hcardZ : (insert (s 0) Z').card = r := by
    rw [Finset.card_insert_of_notMem hα]
    omega
  have hcardS : (S.erase 0).card = r := by
    rw [Finset.card_erase_of_mem h0, hS]
    rfl
  have hall : ∀ μ ∈ S.erase 0, e μ = 0 := by
    intro μ hμ
    by_contra hne
    have hlt := card_zeros_lt (S.erase 0) (fun μ => μ * e μ) (insert (s 0) Z')
      ⟨μ, hμ, mul_ne_zero (Finset.ne_of_mem_erase hμ) hne⟩ hzeros
    omega
  have hconst : ∀ t, esum S e t = e 0 := by
    intro t
    have e2 := esum_insert (Finset.notMem_erase (0 : ℝ) S) e t
    rw [Finset.insert_erase h0] at e2
    have h2 : esum (S.erase 0) e t = 0 := by
      unfold esum
      exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
    rw [e2, h2]
    simp
  have h1 := hsign 0
  have h2 := hsign ⟨1, by omega⟩
  rw [hconst] at h1 h2
  simp at h1 h2
  linarith

/-! ## Lowering one exponent -/

/-- **Lowering one exponent does not decrease the derivative of the interpolant.** -/
theorem move_compare (S : Finset ℝ) (hS : S.card = r + 1) (h0 : (0 : ℝ) ∈ S) (hr : 1 ≤ r)
    (s : Fin (r + 1) → ℝ) (hs : StrictMono s) {lam lam' : ℝ} (hlam : lam ∈ S)
    (hlam' : lam' ∉ S) (hlt : lam' < lam) (_hlam0 : lam ≠ 0) (u τ : ℝ → ℝ)
    (hu : ∀ k, esum S u (s k) = (-1) ^ (k : ℕ))
    (hτ : ∀ k, esum (insert lam' (S.erase lam)) τ (s k) = (-1) ^ (k : ℕ)) :
    |esum S (fun μ => μ * u μ) (s 0)| ≤
      |esum (insert lam' (S.erase lam)) (fun μ => μ * τ μ) (s 0)| := by
  classical
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℝ, S' = insert lam' (S.erase lam) := ⟨_, rfl⟩
  rw [← hS'] at hτ ⊢
  have hlam'e : lam' ∉ S.erase lam := fun h => hlam' (Finset.mem_of_mem_erase h)
  have hS'card : S'.card = r + 1 := by
    rw [hS', Finset.card_insert_of_notMem hlam'e, Finset.card_erase_of_mem hlam, hS]
    rfl
  have hlamS' : lam ∉ S' := by
    rw [hS', Finset.mem_insert]
    rintro (h | h)
    · exact (ne_of_gt hlt) h
    · exact (Finset.notMem_erase lam S) h
  have hlam'S' : lam' ∈ S' := by
    rw [hS']
    exact Finset.mem_insert_self _ _
  obtain ⟨R, hR⟩ : ∃ R : Finset ℝ, R = insert lam S' := ⟨_, rfl⟩
  have hS'R : S' ⊆ R := by
    rw [hR]
    exact Finset.subset_insert _ _
  have hSR : S ⊆ R := by
    intro μ hμ
    rw [hR, hS']
    by_cases h : μ = lam
    · rw [h]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hμ⟩))
  have hRcard : R.card = r + 2 := by
    rw [hR, Finset.card_insert_of_notMem hlamS', hS'card]
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ,
      e = fun μ => (if μ ∈ S' then τ μ else 0) - (if μ ∈ S then u μ else 0) := ⟨_, rfl⟩
  have hval : ∀ t, esum R e t = esum S' τ t - esum S u t := by
    intro t
    rw [← esum_extend hS'R τ t, ← esum_extend hSR u t, he]
    unfold esum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hder : ∀ t, esum R (fun μ => μ * e μ) t =
      esum S' (fun μ => μ * τ μ) t - esum S (fun μ => μ * u μ) t := by
    intro t
    rw [← esum_extend hS'R (fun μ => μ * τ μ) t, ← esum_extend hSR (fun μ => μ * u μ) t, he]
    unfold esum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases h1 : μ ∈ S' <;> by_cases h2 : μ ∈ S <;> simp only [h1, h2, if_true, if_false] <;> ring
  obtain ⟨-, -, -, -, hτsign⟩ := interp_sign S' hS'card s hs τ hτ
  have hτlam' := hτsign lam' hlam'S'
  have helam' : e lam' = τ lam' := by
    rw [he]
    simp only [hlam'S', hlam', if_true, if_false, sub_zero]
  have hzero : ∀ z ∈ Finset.univ.image s, esum R e z = 0 := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hval, hτ k, hu k, sub_self]
  have hZcard : (Finset.univ.image s).card + 1 = R.card := by
    rw [Finset.card_image_of_injective _ hs.injective, Finset.card_univ, Fintype.card_fin, hRcard]
  have hne : ∃ μ ∈ R, e μ ≠ 0 := by
    refine ⟨lam', hS'R hlam'S', ?_⟩
    rw [helam']
    intro h
    rw [h, mul_zero] at hτlam'
    exact lt_irrefl _ hτlam'
  obtain ⟨ε, hε, hcoef, hleft⟩ := sign_structure R e (Finset.univ.image s) hne hzero hZcard
  have hfilter : R.filter (fun ν => ν < lam') = S'.filter (fun ν => ν < lam') := by
    rw [hR, Finset.filter_insert, if_neg (not_lt.2 hlt.le)]
  have hc1 := hcoef lam' (hS'R hlam'S')
  rw [hfilter, helam'] at hc1
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · rw [h] at hc1
      have e1 : (-1 : ℝ) * (-1) ^ (Finset.filter (fun ν => ν < lam') S').card * τ lam' =
          -((-1) ^ (Finset.filter (fun ν => ν < lam') S').card * τ lam') := by ring
      rw [e1] at hc1
      linarith
  have hpos : ∀ t, t < s 0 → 0 < esum R e t := by
    intro t ht
    have h1 := hleft t fun z hz => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact lt_of_lt_of_le ht (hs.monotone (Fin.zero_le k))
    rw [hε1, one_mul] at h1
    exact h1
  have hd0 : esum R (fun μ => μ * e μ) (s 0) ≤ 0 :=
    deriv_nonpos_of_pos_left (hasDerivAt_esum R e (s 0))
      (hzero (s 0) (Finset.mem_image_of_mem s (Finset.mem_univ 0))) hpos
  have hU := interp_deriv_neg S hS h0 hr s hs u hu
  rw [hder] at hd0
  rw [abs_of_neg hU, abs_of_neg (by linarith)]
  linarith

/-! ## The chain of comparisons -/

/-- **Comparison with a lower system.** If the exponents of `S` outside `Gam` lie above all
exponents of `Gam`, the derivative at the first node of the interpolant of `S` is at most that of
the interpolant of `Gam` in absolute value. -/
theorem chain (Gam : Finset ℝ) (hGam : Gam.card = r + 1) (hGam0 : (0 : ℝ) ∈ Gam) (hr : 1 ≤ r)
    (s : Fin (r + 1) → ℝ) (hs : StrictMono s) (w : ℝ → ℝ)
    (hw : ∀ k, esum Gam w (s k) = (-1) ^ (k : ℕ)) :
    ∀ (N : ℕ) (S : Finset ℝ), (S \ Gam).card = N → S.card = r + 1 → (0 : ℝ) ∈ S →
      (∀ μ ∈ S \ Gam, ∀ γ ∈ Gam, γ < μ) → ∀ u : ℝ → ℝ, (∀ k, esum S u (s k) = (-1) ^ (k : ℕ)) →
        |esum S (fun μ => μ * u μ) (s 0)| ≤ |esum Gam (fun μ => μ * w μ) (s 0)| := by
  classical
  intro N
  induction N with
  | zero =>
    intro S hN hS h0 _ u hu
    have hsub : S ⊆ Gam := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hN)
    have hSGam : S = Gam := Finset.eq_of_subset_of_card_le hsub (by rw [hGam, hS])
    rw [hSGam] at hu ⊢
    have h := deriv_le_of_interp Gam hGam hGam0 hr s hs w hw u one_pos (fun k => by
      rw [hu k]
      simp)
    rw [one_mul] at h
    exact h
  | succ N ih =>
    intro S hN hS h0 hbig u hu
    have hne : (S \ Gam).Nonempty := by
      rw [← Finset.card_pos, hN]
      omega
    obtain ⟨lam, hlamm⟩ := hne
    have hlamS : lam ∈ S := (Finset.mem_sdiff.1 hlamm).1
    have hlamGam : lam ∉ Gam := (Finset.mem_sdiff.1 hlamm).2
    have hne2 : (Gam \ S).Nonempty := by
      rw [← Finset.card_pos, ← Finset.card_sdiff_comm (by rw [hS, hGam] : S.card = Gam.card), hN]
      omega
    obtain ⟨γ, hγm⟩ := hne2
    have hγGam : γ ∈ Gam := (Finset.mem_sdiff.1 hγm).1
    have hγS : γ ∉ S := (Finset.mem_sdiff.1 hγm).2
    have hlt : γ < lam := hbig lam hlamm γ hγGam
    have hlam0 : lam ≠ 0 := fun h => hlamGam (by rw [h]; exact hGam0)
    obtain ⟨S', hS'⟩ : ∃ S' : Finset ℝ, S' = insert γ (S.erase lam) := ⟨_, rfl⟩
    have hγe : γ ∉ S.erase lam := fun h => hγS (Finset.mem_of_mem_erase h)
    have hS'card : S'.card = r + 1 := by
      rw [hS', Finset.card_insert_of_notMem hγe, Finset.card_erase_of_mem hlamS, hS]
      rfl
    have h0' : (0 : ℝ) ∈ S' := by
      rw [hS']
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hlam0 h.symm, h0⟩)
    have hsd : S' \ Gam = (S \ Gam).erase lam := by
      ext μ
      rw [hS']
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h | ⟨h1, h2⟩, h3⟩
        · rw [h] at h3
          exact absurd hγGam h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hN' : (S' \ Gam).card = N := by
      rw [hsd, Finset.card_erase_of_mem hlamm, hN]
      rfl
    have hbig' : ∀ μ ∈ S' \ Gam, ∀ γ' ∈ Gam, γ' < μ := fun μ hμ => by
      rw [hsd] at hμ
      exact hbig μ (Finset.mem_of_mem_erase hμ)
    obtain ⟨τ, hτ⟩ := exists_interp S' hS'card s hs.injective (fun k => (-1 : ℝ) ^ (k : ℕ))
    have h1 := ih S' hN' hS'card h0' hbig' τ hτ
    have hτ' : ∀ k, esum (insert γ (S.erase lam)) τ (s k) = (-1) ^ (k : ℕ) := by
      rw [← hS']
      exact hτ
    have h2 := move_compare S hS h0 hr s hs hlamS hγS hlt hlam0 u τ hu hτ'
    rw [← hS'] at h2
    exact h2.trans h1

end SampQueryLB.Dev.BE

end

-- ==================== P2M.SampQueryLB.BE.Cheb ====================

section

/-!
# The Chebyshev polynomial in `e^{δ t}`

The explicit case of the endpoint inequality of P. Borwein and T. Erdelyi, *Upper bounds for
the derivative of exponential sums*, Proc. Amer. Math. Soc. 123 (1995), 1481-1486, Theorem 1:
for the exponents `0, δ, 2δ, ..., rδ` the exponential sums are the polynomials of degree at most
`r` in `x = e^{δ t}`, and `W(t) = T_r((A + B - 2 e^{δ t}) / (B - A))`, `A = e^{δ α}`,
`B = e^{δ β}`, takes the values `(-1)^k` at the points `s_k` with
`e^{δ s_k} = (A + B)/2 - ((B - A)/2) cos(k π / r)`. Its derivative at `s_0 = α` is
`-2 r² δ A / (B - A)`, which is at most `2 r² / (β - α)` in absolute value.
-/

open Polynomial

namespace SampQueryLB.Dev.BE

variable {r : ℕ}

/-- The Chebyshev points in the variable `x = e^{δ t}`. -/
noncomputable def xnode (A B : ℝ) (r k : ℕ) : ℝ :=
  (A + B) / 2 - (B - A) / 2 * Real.cos (k * Real.pi / r)

lemma xnode_zero (A B : ℝ) (r : ℕ) : xnode A B r 0 = A := by
  unfold xnode
  simp
  ring

lemma xnode_mem {A B : ℝ} (hAB : A < B) (r k : ℕ) : A ≤ xnode A B r k ∧ xnode A B r k ≤ B := by
  unfold xnode
  have h1 := Real.neg_one_le_cos (k * Real.pi / r)
  have h2 := Real.cos_le_one (k * Real.pi / r)
  have hpos : 0 < (B - A) / 2 := by linarith
  constructor <;> nlinarith

lemma xnode_lt {A B : ℝ} (hAB : A < B) (hr : 1 ≤ r) {k l : ℕ} (hkl : k < l) (hl : l ≤ r) :
    xnode A B r k < xnode A B r l := by
  unfold xnode
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hk0 : (0 : ℝ) ≤ k * Real.pi / r := by positivity
  have hlπ : (l : ℝ) * Real.pi / r ≤ Real.pi := by
    rw [div_le_iff₀ hrpos]
    have : (l : ℝ) ≤ r := by exact_mod_cast hl
    nlinarith [Real.pi_pos]
  have hlt : (k : ℝ) * Real.pi / r < l * Real.pi / r := by
    have : (k : ℝ) < l := by exact_mod_cast hkl
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this Real.pi_pos) hrpos
  have hcos : Real.cos (l * Real.pi / r) < Real.cos (k * Real.pi / r) :=
    Real.strictAntiOn_cos ⟨hk0, le_trans hlt.le hlπ⟩ ⟨le_trans hk0 hlt.le, hlπ⟩ hlt
  have hpos : 0 < (B - A) / 2 := by linarith
  nlinarith

/-- The polynomial `T_r((A + B - 2x)/(B - A))`. -/
noncomputable def chebP (A B : ℝ) (r : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ r).comp (C (-(2 / (B - A))) * X + C ((A + B) / (B - A)))

lemma natDegree_chebP_lt (A B : ℝ) (r : ℕ) : (chebP A B r).natDegree < r + 1 := by
  unfold chebP
  have h1 := natDegree_comp_le (p := Chebyshev.T ℝ (r : ℤ))
    (q := C (-(2 / (B - A))) * X + C ((A + B) / (B - A)))
  have h2 : (Chebyshev.T ℝ (r : ℤ)).natDegree = r := by
    rw [Chebyshev.natDegree_T]
    simp
  have h3 : (C (-(2 / (B - A))) * X + C ((A + B) / (B - A)) : ℝ[X]).natDegree ≤ 1 :=
    natDegree_linear_le
  rw [h2] at h1
  have h4 : r * (C (-(2 / (B - A))) * X + C ((A + B) / (B - A)) : ℝ[X]).natDegree ≤ r * 1 :=
    Nat.mul_le_mul_left r h3
  omega

lemma eval_chebP (A B : ℝ) (r : ℕ) (x : ℝ) :
    (chebP A B r).eval x = (Chebyshev.T ℝ r).eval (-(2 / (B - A)) * x + (A + B) / (B - A)) := by
  unfold chebP
  simp

/-- The exponents `0, δ, ..., r δ`. -/
noncomputable def gammaSet (δ : ℝ) (r : ℕ) : Finset ℝ :=
  (Finset.range (r + 1)).image fun j : ℕ => (j : ℝ) * δ

/-- The coefficients of `W` on the exponents `j δ`. -/
noncomputable def chebW (δ A B : ℝ) (r : ℕ) (μ : ℝ) : ℝ := (chebP A B r).coeff ⌊μ / δ⌋₊

lemma injective_mul_const {δ : ℝ} (hδ : 0 < δ) : Function.Injective fun j : ℕ => (j : ℝ) * δ := by
  intro i j h
  have h1 : (i : ℝ) = j := mul_right_cancel₀ hδ.ne' h
  exact_mod_cast h1

/-- The exponential sum `W` is `T_r` of an affine function of `e^{δ t}`. -/
lemma esum_cheb {δ : ℝ} (hδ : 0 < δ) (A B : ℝ) (r : ℕ) (t : ℝ) :
    esum (gammaSet δ r) (chebW δ A B r) t =
      (Chebyshev.T ℝ r).eval (-(2 / (B - A)) * Real.exp (δ * t) + (A + B) / (B - A)) := by
  classical
  rw [← eval_chebP, eval_eq_sum_range' (natDegree_chebP_lt A B r)]
  unfold esum gammaSet
  rw [Finset.sum_image fun i _ j _ h => injective_mul_const hδ h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : chebW δ A B r ((j : ℝ) * δ) = (chebP A B r).coeff j := by
    unfold chebW
    rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
  have h2 : Real.exp ((j : ℝ) * δ * t) = Real.exp (δ * t) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h1, h2]

lemma hasDerivAt_cheb_arg (δ A B t : ℝ) :
    HasDerivAt (fun x : ℝ => -(2 / (B - A)) * Real.exp (δ * x) + (A + B) / (B - A))
      (-(2 / (B - A)) * (Real.exp (δ * t) * δ)) t := by
  have h1 : HasDerivAt (fun x : ℝ => δ * x) δ t := by
    have h := (hasDerivAt_id t).const_mul δ
    rw [mul_one] at h
    exact h
  exact ((h1.exp).const_mul (-(2 / (B - A)))).add_const _

/-- **The system of the Chebyshev polynomial in `e^{δ t}`.** -/
theorem cheb_system (hr : 1 ≤ r) {α β δ : ℝ} (hαβ : α < β) (hδ : 0 < δ) :
    ∃ (Gam : Finset ℝ) (s : Fin (r + 1) → ℝ) (w : ℝ → ℝ),
      Gam.card = r + 1 ∧ (0 : ℝ) ∈ Gam ∧ (∀ γ ∈ Gam, γ ≤ r * δ) ∧ StrictMono s ∧ s 0 = α ∧
      (∀ k, s k ∈ Set.Icc α β) ∧ (∀ k, esum Gam w (s k) = (-1) ^ (k : ℕ)) ∧
      |esum Gam (fun μ => μ * w μ) (s 0)| ≤ 2 * (r : ℝ) ^ 2 / (β - α) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (δ * α) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (δ * β) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact Real.exp_pos _
  have hAB : A < B := by
    rw [hA, hB]
    exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hαβ hδ)
  have hBA : 0 < B - A := sub_pos.2 hAB
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hxpos : ∀ k : ℕ, 0 < xnode A B r k := fun k => lt_of_lt_of_le hA0 (xnode_mem hAB r k).1
  obtain ⟨s, hs⟩ : ∃ s : Fin (r + 1) → ℝ,
      s = fun k : Fin (r + 1) => Real.log (xnode A B r (k : ℕ)) / δ := ⟨_, rfl⟩
  have hexp : ∀ k : Fin (r + 1), Real.exp (δ * s k) = xnode A B r k := by
    intro k
    rw [hs]
    show Real.exp (δ * (Real.log (xnode A B r k) / δ)) = xnode A B r k
    rw [mul_div_cancel₀ _ hδ.ne', Real.exp_log (hxpos k)]
  have hlogA : Real.log A = δ * α := by
    rw [hA, Real.log_exp]
  have hlogB : Real.log B = δ * β := by
    rw [hB, Real.log_exp]
  have hs0 : s 0 = α := by
    rw [hs]
    show Real.log (xnode A B r ((0 : Fin (r + 1)) : ℕ)) / δ = α
    rw [Fin.val_zero, xnode_zero, hlogA, mul_div_cancel_left₀ _ hδ.ne']
  have hmono : StrictMono s := by
    intro k l hkl
    rw [hs]
    show Real.log (xnode A B r k) / δ < Real.log (xnode A B r l) / δ
    have hx : xnode A B r k < xnode A B r l :=
      xnode_lt hAB hr (Fin.lt_def.1 hkl) (Nat.lt_succ_iff.1 l.2)
    exact div_lt_div_of_pos_right (Real.log_lt_log (hxpos k) hx) hδ
  have hmem : ∀ k, s k ∈ Set.Icc α β := by
    intro k
    rw [hs]
    show Real.log (xnode A B r k) / δ ∈ Set.Icc α β
    have h1 := Real.log_le_log hA0 (xnode_mem hAB r k).1
    have h2 := Real.log_le_log (hxpos k) (xnode_mem hAB r k).2
    rw [hlogA] at h1
    rw [hlogB] at h2
    constructor
    · rw [le_div_iff₀ hδ]
      linarith
    · rw [div_le_iff₀ hδ]
      linarith
  have hGamcard : (gammaSet δ r).card = r + 1 := by
    unfold gammaSet
    rw [Finset.card_image_of_injective _ (injective_mul_const hδ), Finset.card_range]
  have hGam0 : (0 : ℝ) ∈ gammaSet δ r := by
    unfold gammaSet
    exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos r), by simp⟩
  have hGamle : ∀ γ ∈ gammaSet δ r, γ ≤ r * δ := by
    intro γ hγ
    unfold gammaSet at hγ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hγ
    have hjr : (j : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact mul_le_mul_of_nonneg_right hjr hδ.le
  -- the values at the nodes
  have hval : ∀ k : Fin (r + 1),
      esum (gammaSet δ r) (chebW δ A B r) (s k) = (-1) ^ (k : ℕ) := by
    intro k
    rw [esum_cheb hδ, hexp k]
    have harg : -(2 / (B - A)) * xnode A B r k + (A + B) / (B - A) =
        Real.cos ((k : ℕ) * Real.pi / r) := by
      unfold xnode
      field_simp
      ring
    rw [harg]
    have hT := Chebyshev.T_real_cos ((k : ℕ) * Real.pi / r) (r : ℤ)
    rw [hT]
    have e : ((r : ℤ) : ℝ) * ((k : ℕ) * Real.pi / r) = (k : ℕ) * Real.pi := by
      push_cast
      field_simp
    rw [e, Real.cos_nat_mul_pi]
  -- the derivative at the first node
  have hfun : esum (gammaSet δ r) (chebW δ A B r) = fun t =>
      (Chebyshev.T ℝ r).eval (-(2 / (B - A)) * Real.exp (δ * t) + (A + B) / (B - A)) :=
    funext fun t => esum_cheb hδ A B r t
  have hexpα : Real.exp (δ * α) = A := hA.symm
  have harg1 : -(2 / (B - A)) * Real.exp (δ * α) + (A + B) / (B - A) = 1 := by
    rw [hexpα]
    field_simp
    ring
  have hd1 := hasDerivAt_esum (gammaSet δ r) (chebW δ A B r) α
  have hd2 : HasDerivAt (fun t => (Chebyshev.T ℝ r).eval
      (-(2 / (B - A)) * Real.exp (δ * t) + (A + B) / (B - A)))
      ((derivative (Chebyshev.T ℝ r)).eval
        (-(2 / (B - A)) * Real.exp (δ * α) + (A + B) / (B - A)) *
        (-(2 / (B - A)) * (Real.exp (δ * α) * δ))) α := by
    have h := (Polynomial.hasDerivAt (Chebyshev.T ℝ (r : ℤ))
      (-(2 / (B - A)) * Real.exp (δ * α) + (A + B) / (B - A))).comp α
      (hasDerivAt_cheb_arg δ A B α)
    exact h
  rw [hfun] at hd1
  have hderiv := hd1.unique hd2
  have hTd : (derivative (Chebyshev.T ℝ (r : ℤ))).eval 1 = (r : ℝ) * r := by
    rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, Chebyshev.U_eval_one]
    push_cast
    ring
  rw [harg1, hTd, hexpα] at hderiv
  refine ⟨gammaSet δ r, s, chebW δ A B r, hGamcard, hGam0, hGamle, hmono, hs0, hmem, hval, ?_⟩
  rw [hs0, hderiv]
  -- `2 r² δ A / (B − A) ≤ 2 r² / (β − α)`
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hBAge : A * (δ * (β - α)) ≤ B - A := by
    have h1 := Real.add_one_le_exp (δ * (β - α))
    have h2 : B = A * Real.exp (δ * (β - α)) := by
      rw [hA, hB, ← Real.exp_add]
      congr 1
      ring
    rw [h2]
    nlinarith
  have e : (r : ℝ) * r * (-(2 / (B - A)) * (A * δ)) = -(2 * (r : ℝ) ^ 2 * (A * δ) / (B - A)) := by
    field_simp
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ hBA hβα]
  have h3 : 2 * (r : ℝ) ^ 2 * (A * (δ * (β - α))) ≤ 2 * (r : ℝ) ^ 2 * (B - A) :=
    mul_le_mul_of_nonneg_left hBAge (by positivity)
  nlinarith

end SampQueryLB.Dev.BE

end

-- ==================== P2M.SampQueryLB.BE.Main ====================

section

/-!
# The Borwein-Erdelyi endpoint inequality

P. Borwein, T. Erdelyi, *Upper bounds for the derivative of exponential sums*, Proc. Amer. Math.
Soc. 123 (1995), 1481-1486, Theorem 1 (the inequality): an exponential sum
`g(t) = b_0 + Σ_{j < r} b_j e^{λ_j t}` with nonnegative exponents satisfies
`|g'(α)| ≤ (2 r² / (β - α)) ‖g‖_{[α, β]}`.

`be_core` is the statement for a set `S` of `r + 1` distinct nonnegative exponents containing
`0`: with `δ` small, the exponents `0, δ, ..., r δ` lie below the positive exponents of `S`; the
interpolant `U` of `S` at the Chebyshev points of `e^{δ t}` is extremal for the derivative at
`α` (`deriv_le_of_interp`), `|U'(α)|` is at most the derivative of the Chebyshev polynomial in
`e^{δ t}` (`chain`), and that is at most `2 r² / (β - α)` (`cheb_system`).
-/

namespace SampQueryLB.Dev.BE

variable {r : ℕ}

/-- **The endpoint inequality for distinct exponents.** -/
theorem be_core (S : Finset ℝ) (hS : S.card = r + 1) (h0 : (0 : ℝ) ∈ S)
    (hnn : ∀ μ ∈ S, 0 ≤ μ) (hr : 1 ≤ r) (c : ℝ → ℝ) {α β M : ℝ} (hαβ : α < β) (hM : 0 < M)
    (hbound : ∀ t ∈ Set.Icc α β, |esum S c t| ≤ M) :
    |esum S (fun μ => μ * c μ) α| ≤ 2 * (r : ℝ) ^ 2 / (β - α) * M := by
  classical
  have hcardE : (S.erase 0).card = r := by
    rw [Finset.card_erase_of_mem h0, hS]
    rfl
  have hEne : (S.erase 0).Nonempty := by
    rw [← Finset.card_pos, hcardE]
    omega
  obtain ⟨lmin, hlmin⟩ : ∃ lmin : ℝ, lmin = (S.erase 0).min' hEne := ⟨_, rfl⟩
  have hlminE : lmin ∈ S.erase 0 := by
    rw [hlmin]
    exact Finset.min'_mem _ hEne
  have hlpos : 0 < lmin :=
    lt_of_le_of_ne (hnn lmin (Finset.mem_of_mem_erase hlminE))
      (Finset.ne_of_mem_erase hlminE).symm
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = lmin / (r + 1) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hrδ : (r : ℝ) * δ < lmin := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Gam, s, w, hGamcard, hGam0, hGamle, hmono, hs0, hmem, hw, hWbound⟩ :=
    cheb_system hr hαβ hδpos
  have hbig : ∀ μ ∈ S \ Gam, ∀ γ ∈ Gam, γ < μ := by
    intro μ hμ γ hγ
    obtain ⟨hμS, hμGam⟩ := Finset.mem_sdiff.1 hμ
    have hμ0 : μ ≠ 0 := fun h => hμGam (by rw [h]; exact hGam0)
    have hle : lmin ≤ μ := by
      rw [hlmin]
      exact Finset.min'_le _ μ (Finset.mem_erase.2 ⟨hμ0, hμS⟩)
    exact lt_of_le_of_lt (hGamle γ hγ) (lt_of_lt_of_le hrδ hle)
  obtain ⟨u, hu⟩ := exists_interp S hS s hmono.injective (fun k => (-1 : ℝ) ^ (k : ℕ))
  have h1 := deriv_le_of_interp S hS h0 hr s hmono u hu c hM (fun k => hbound (s k) (hmem k))
  have h2 := chain Gam hGamcard hGam0 hr s hmono w hw (S \ Gam).card S rfl hS h0 hbig u hu
  rw [hs0] at h1 h2 hWbound
  calc |esum S (fun μ => μ * c μ) α| ≤ M * |esum S (fun μ => μ * u μ) α| := h1
    _ ≤ M * (2 * (r : ℝ) ^ 2 / (β - α)) := mul_le_mul_of_nonneg_left (h2.trans hWbound) hM.le
    _ = 2 * (r : ℝ) ^ 2 / (β - α) * M := mul_comm _ _

/-- **The Borwein-Erdelyi endpoint inequality.** -/
theorem borwein_erdelyi_endpoint_main {r : ℕ} (b₀ : ℝ) (b lam : Fin r → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (g : ℝ → ℝ) (hg : ∀ t, g t = b₀ + ∑ j, b j * Real.exp (lam j * t))
    (α β : ℝ) (hαβ : α < β) (M : ℝ) (hM : ∀ t ∈ Set.Icc α β, |g t| ≤ M) :
    |deriv g α| ≤ 2 * (r : ℝ) ^ 2 / (β - α) * M := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℝ, S = insert 0 (Finset.univ.image lam) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ,
      c = fun μ => (if μ = 0 then b₀ else 0) + ∑ j, if lam j = μ then b j else 0 := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ∈ S := by
    rw [hSdef]
    exact Finset.mem_insert_self _ _
  have hlamS : ∀ j, lam j ∈ S := fun j => by
    rw [hSdef]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem lam (Finset.mem_univ j))
  have hnn : ∀ μ ∈ S, 0 ≤ μ := by
    intro μ hμ
    rw [hSdef] at hμ
    rcases Finset.mem_insert.1 hμ with h | h
    · rw [h]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hlam j
  -- `g` is the exponential sum on `S`
  have hgS : g = esum S c := by
    funext t
    rw [hg t, hcdef]
    unfold esum
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro μ _ hμ
        rw [if_neg hμ, zero_mul]
      · intro h
        exact absurd h0 h
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (lam j)]
      · rw [if_pos rfl]
      · intro μ _ hμ
        rw [if_neg fun h => hμ h.symm, zero_mul]
      · intro h
        exact absurd (hlamS j) h
  have hder : deriv g α = esum S (fun μ => μ * c μ) α := by
    rw [hgS]
    exact (hasDerivAt_esum S c α).deriv
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α ⟨le_rfl, hαβ.le⟩)
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hScard : S.card ≤ r + 1 := by
    rw [hSdef]
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 : (Finset.univ.image lam).card ≤ (Finset.univ : Finset (Fin r)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hSpos : 0 < S.card := Finset.card_pos.2 ⟨0, h0⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  rw [hder]
  by_cases hm0 : m = 0
  · -- the sum is constant
    have hE : S.erase 0 = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem h0, hm, hm0]
    rw [esum_erase_zero h0, hE]
    unfold esum
    rw [Finset.sum_empty, abs_zero]
    positivity
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
    have hmr : (m : ℝ) ≤ r := by
      have : m ≤ r := by omega
      exact_mod_cast this
    have hm0r : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by exact_mod_cast hm1) hmr
    have hK : 0 < 2 * (r : ℝ) ^ 2 / (β - α) := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (2 * (r : ℝ) ^ 2 / (β - α)) := div_pos hε hK
    have h1 := be_core S hm h0 hnn hm1 c hαβ
      (add_pos_of_nonneg_of_pos hM0 hε') (fun t ht => by
        rw [← hgS]
        exact (hM t ht).trans (le_add_of_nonneg_right hε'.le))
    have hsq : (m : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hm0r hmr 2
    have h2 : 2 * (m : ℝ) ^ 2 / (β - α) ≤ 2 * (r : ℝ) ^ 2 / (β - α) :=
      div_le_div_of_nonneg_right (by linarith) hβα.le
    have h3 : 2 * (m : ℝ) ^ 2 / (β - α) * (M + ε / (2 * (r : ℝ) ^ 2 / (β - α))) ≤
        2 * (r : ℝ) ^ 2 / (β - α) * (M + ε / (2 * (r : ℝ) ^ 2 / (β - α))) :=
      mul_le_mul_of_nonneg_right h2 (add_nonneg hM0 hε'.le)
    have h4 : 2 * (r : ℝ) ^ 2 / (β - α) * (M + ε / (2 * (r : ℝ) ^ 2 / (β - α))) =
        2 * (r : ℝ) ^ 2 / (β - α) * M + ε := by
      rw [mul_add, mul_div_cancel₀ _ hK.ne']
    linarith

end SampQueryLB.Dev.BE

end

-- ==================== the statement ====================

section

theorem solution {r : ℕ} (b₀ : ℝ) (b lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (g : ℝ → ℝ) (hg : ∀ t, g t = b₀ + ∑ j, b j * Real.exp (lam j * t))
    (α β : ℝ) (hαβ : α < β) (M : ℝ) (hM : ∀ t ∈ Set.Icc α β, |g t| ≤ M) :
    |deriv g α| ≤ 2 * (r : ℝ) ^ 2 / (β - α) * M :=
  SampQueryLB.Dev.BE.borwein_erdelyi_endpoint_main b₀ b lam hlam g hg α β hαβ M hM

end
