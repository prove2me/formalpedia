-- Prove2me | solution 1 for Noba2018.Periodic.deterministicPeriodicGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:59.761717+00:00
-- url     : https://prove2.me/submissions/c19ce72b-98ad-46c7-9c4b-5f22e674e2c2

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0)
    (ω : Ω) (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hpath : ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hmono : StrictMono (fun n => T n ω))
    (hcount : ∀ n t, T n ω ≤ t ↔ n < count T t ω) :
    (∀ n, barrierPayments L x 0 T n ω =
      (if n=0 then x else 0)+L.c*((T n ω : ℝ) -
        (match n with | 0 => 0 | j+1 => (T j ω : ℝ)))) ∧
      ruin L x T (barrierPayments L x 0 T) ω = ⊤ := by
  let R := barrierRecord L x 0 T ω
  let a := barrierPayments L x 0 T
  have hR (n : ℕ) : R (n+1) = x+L.c*(T n ω : ℝ) := by
    induction n with
    | zero =>
      change max (0:ℝ) (x+L.X (T 0 ω) ω-0) = x+L.c*(T 0 ω : ℝ)
      rw [hpath,sub_zero]
      exact max_eq_right (add_nonneg hx (mul_nonneg hc (T 0 ω).2))
    | succ n ih =>
      change max (R (n+1)) (x+L.X (T (n+1) ω) ω-0) =
        x+L.c*(T (n+1) ω : ℝ)
      rw [ih,hpath,sub_zero]
      exact max_eq_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hmono.monotone (Nat.le_succ n))) hc) _)
  have hpay (n : ℕ) : a n ω = R (n+1)-R n := rfl
  have hp (n : ℕ) : a n ω =
      (if n=0 then x else 0)+L.c*((T n ω : ℝ) -
        (match n with | 0 => 0 | j+1 => (T j ω : ℝ))) := by
    rw [hpay]
    cases n with
    | zero =>
      rw [hR 0]
      simp [R,barrierRecord]
    | succ j =>
      rw [hR (j+1),hR j]
      simp only [Nat.succ_ne_zero,if_false,zero_add]
      ring
  refine ⟨hp,?_⟩
  have hTel (n : ℕ) : (∑ j ∈ Finset.range n, a j ω) = R n := by
    induction n with
    | zero => simp [R,barrierRecord]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,hpay]
      ring
  have hPaid (t : ℝ≥0) : paid T a t ω = R (count T t ω) := by
    let k := count T t ω
    unfold paid
    simp_rw [hcount]
    change (∑' n : ℕ, if n<k then a n ω else 0) = R k
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Eq.trans (Finset.sum_congr rfl ?_) (hTel k)
      intro n hn
      exact if_pos (Finset.mem_range.mp hn)
    · intro n hn
      exact if_neg (fun h => hn (Finset.mem_range.mpr h))
  have hSafe (t : ℝ≥0) : 0 ≤ riskProcess L x (paid T a) t ω := by
    unfold riskProcess
    rw [hpath,hPaid]
    cases hk : count T t ω with
    | zero => simpa [R,barrierRecord] using add_nonneg hx (mul_nonneg hc t.2)
    | succ j =>
      rw [hR j]
      have hTi : T j ω ≤ t := (hcount j t).2 (by rw [hk]; exact Nat.lt_succ_self j)
      have hd := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hTi) hc
      linarith
  change ruinTime L x (paid T a) ω = ⊤
  have H (t : ℝ≥0) : ¬ riskProcess L x (paid T a) t ω < 0 := not_lt.mpr (hSafe t)
  unfold ruinTime
  simp [H]

#print axioms solution
