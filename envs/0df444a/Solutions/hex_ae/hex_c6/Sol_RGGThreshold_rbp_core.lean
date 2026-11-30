-- Prove2me | solution 1 for RGGThreshold.rbp_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:55.197439+00:00
-- url     : https://prove2.me/submissions/2890ce53-ed49-4fe7-bae5-0a894f2dc2bb

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

namespace RBPalg

lemma ratio (P D e I Q s : ℝ) (hD : 0 < D) (hPD : |P - D| ≤ e) (he : e ≤ D / 2)
    (hI : |I - D * Q / s| ≤ e / s) (hs : 0 < s) :
    |I / P - Q / s| ≤ 2 * e * (1 + |Q|) / (D * s) := by
  have hP : D / 2 ≤ P := by have := (abs_le.1 hPD).1; linarith
  have hP0 : 0 < P := by linarith
  have e0 : 0 ≤ e := (abs_nonneg _).trans hPD
  have key : I / P - Q / s = (I - D * Q / s) / P + Q * (D - P) / (s * P) := by
    field_simp; ring
  rw [key]
  have h1 : |(I - D * Q / s) / P| ≤ e / s / P := by
    rw [abs_div, abs_of_pos hP0]; exact div_le_div_of_nonneg_right hI hP0.le
  have h2 : |Q * (D - P) / (s * P)| ≤ |Q| * e / (s * P) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hs hP0), abs_sub_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPD (abs_nonneg _))
      (mul_pos hs hP0).le
  have h3 : e / s / P + |Q| * e / (s * P) = e * (1 + |Q|) / (s * P) := by
    field_simp
  have h4 : e * (1 + |Q|) / (s * P) ≤ 2 * e * (1 + |Q|) / (D * s) := by
    rw [div_le_div_iff₀ (mul_pos hs hP0) (mul_pos hD hs)]
    have : 0 ≤ e * (1 + |Q|) := mul_nonneg e0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hP (mul_nonneg this hs.le)]
  calc _ ≤ |(I - D * Q / s) / P| + |Q * (D - P) / (s * P)| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma geo (d m ε ρ ρv : ℝ) (hd : 0 < d) (hm : d / 2 ≤ m) (hmd : m ≤ d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 100) (hρ : 0 < ρ) (hρv : 0 < ρv) (h1 : |ρ ^ 2 - m / d| ≤ ε)
    (h2 : |ρv ^ 2 - m / d| ≤ ε) :
    |Real.sqrt m / (Real.sqrt d * (ρ * ρv)) - 1| ≤ 4 * ((d - m) / d + 6 * ε) ∧
    |ρ / Real.sqrt m - 1 / Real.sqrt d| ≤ 4 * ε / Real.sqrt d ∧
    |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d := by
  obtain ⟨a, ha⟩ : ∃ a, a = m / d := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hd]; exact hmd
  have ha2 : 1 / 2 ≤ a := by rw [ha, le_div_iff₀ hd]; linarith
  have hm0 : 0 < m := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt a := ⟨_, rfl⟩
  have hr2 : r ^ 2 = a := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr ha1
  have hr7 : 7 / 10 ≤ r := by nlinarith
  have hsm : Real.sqrt m = r * Real.sqrt d := by
    rw [hr, ← Real.sqrt_mul (by linarith), ha, div_mul_cancel₀ _ hd.ne']
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  -- product
  have hpp : |ρ * ρv - a| ≤ 6 * ε := by
    have hq : |(ρ * ρv) ^ 2 - a ^ 2| ≤ 3 * ε := by
      have e : (ρ * ρv) ^ 2 - a ^ 2 = (ρ ^ 2 - a) * ρv ^ 2 + a * (ρv ^ 2 - a) := by ring
      rw [e]
      have hv : ρv ^ 2 ≤ 2 := by linarith
      have t1 : |(ρ ^ 2 - a) * ρv ^ 2| ≤ ε * 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ρv)]
        exact mul_le_mul h1 hv (sq_nonneg _) hε0
      have t2 : |a * (ρv ^ 2 - a)| ≤ 1 * ε := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
        exact mul_le_mul ha1 h2 (abs_nonneg _) zero_le_one
      calc _ ≤ |(ρ ^ 2 - a) * ρv ^ 2| + |a * (ρv ^ 2 - a)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hpos : 1 / 2 ≤ ρ * ρv + a := by nlinarith [mul_pos hρ hρv]
    have e : (ρ * ρv) ^ 2 - a ^ 2 = (ρ * ρv - a) * (ρ * ρv + a) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < ρ * ρv + a)] at hq
    nlinarith [abs_nonneg (ρ * ρv - a)]
  obtain ⟨hpa, hpb⟩ := abs_le.1 hpp
  have hpq : 1 / 4 ≤ ρ * ρv := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hrr : r * Real.sqrt d / (Real.sqrt d * (ρ * ρv)) = r / (ρ * ρv) := by
      field_simp
    rw [hsm, hrr]
    have hra : |r - ρ * ρv| ≤ (1 - a) + 6 * ε := by
      have : r - a ≤ 1 - a := by nlinarith
      have : 0 ≤ r - a := by nlinarith
      rw [abs_le]; constructor <;> linarith
    have e1 : (d - m) / d = 1 - a := by rw [ha]; field_simp
    rw [e1, div_sub_one (by linarith : ρ * ρv ≠ 0), abs_div, abs_of_pos (by linarith : 0 < ρ * ρv),
      div_le_iff₀ (by linarith : 0 < ρ * ρv)]
    have h0 : 0 ≤ 1 - a + 6 * ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpq h0]
  · rw [hsm]
    have hρr : |ρ - r| ≤ 2 * ε := by
      have e : ρ ^ 2 - a = (ρ - r) * (ρ + r) := by rw [← hr2]; ring
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < ρ + r)] at h1
      nlinarith [abs_nonneg (ρ - r)]
    have e : ρ / (r * Real.sqrt d) - 1 / Real.sqrt d = (ρ - r) / r / Real.sqrt d := by
      field_simp
    rw [e, abs_div, abs_div, abs_of_pos hsd, abs_of_pos (by linarith : 0 < r)]
    apply div_le_div_of_nonneg_right _ hsd.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have e : ρ ^ 2 / m - 1 / d = (ρ ^ 2 - a) / m := by rw [ha]; field_simp
    rw [e, abs_div, abs_of_pos hm0, div_le_div_iff₀ hm0 hd]
    nlinarith [abs_nonneg (ρ ^ 2 - a)]

lemma mean_comb (J1 P I1 L ρ ℓ z T u c D τb ε E₁ W R1 sm sd : ℝ) (hP : 0 < P) (hsm : 0 < sm)
    (hsd : 0 < sd) (hJ1 : |J1 - ρ * I1| ≤ τb) (hr : |I1 / P - L / sm| ≤ R1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρm : |ρ / sm - 1 / sd| ≤ 4 * ε / sd)
    (hLT : |L - ℓ - ℓ * (z - ℓ) * (z - T)| ≤ W) (hTu : |T - (z - u)| ≤ E₁) (hu : u = sd * c) :
    |J1 / P - (ℓ / sd + ℓ * (z - ℓ) * c)| ≤
      τb / P + R1 + 4 * ε / sd * |L| + (|ℓ * (z - ℓ)| * E₁ + W) / sd := by
  have key : J1 / P - (ℓ / sd + ℓ * (z - ℓ) * c) =
      (J1 - ρ * I1) / P + ρ * (I1 / P - L / sm) + (ρ / sm - 1 / sd) * L +
        (L - ℓ - ℓ * (z - ℓ) * (z - T)) / sd + ℓ * (z - ℓ) * ((z - T) - u) / sd := by
    rw [hu]; field_simp; ring
  rw [key]
  have t1 : |(J1 - ρ * I1) / P| ≤ τb / P := by
    rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right hJ1 hP.le
  have t2 : |ρ * (I1 / P - L / sm)| ≤ R1 := by
    rw [abs_mul, abs_of_nonneg hρ0]
    calc ρ * |I1 / P - L / sm| ≤ 1 * |I1 / P - L / sm| :=
          mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)
      _ ≤ R1 := by rw [one_mul]; exact hr
  have t3 : |(ρ / sm - 1 / sd) * L| ≤ 4 * ε / sd * |L| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hρm (abs_nonneg _)
  have t4 : |(L - ℓ - ℓ * (z - ℓ) * (z - T)) / sd| ≤ W / sd := by
    rw [abs_div, abs_of_pos hsd]; exact div_le_div_of_nonneg_right hLT hsd.le
  have t5 : |ℓ * (z - ℓ) * ((z - T) - u) / sd| ≤ |ℓ * (z - ℓ)| * E₁ / sd := by
    rw [abs_div, abs_of_pos hsd, abs_mul]
    apply div_le_div_of_nonneg_right _ hsd.le
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show (z - T) - u = -(T - (z - u)) by ring, abs_neg]; exact hTu
  have e5 : (|ℓ * (z - ℓ)| * E₁ + W) / sd = W / sd + |ℓ * (z - ℓ)| * E₁ / sd := by ring
  rw [e5]
  calc _ ≤ |(J1 - ρ * I1) / P| + |ρ * (I1 / P - L / sm)| + |(ρ / sm - 1 / sd) * L| +
        |(L - ℓ - ℓ * (z - ℓ) * (z - T)) / sd| + |ℓ * (z - ℓ) * ((z - T) - u) / sd| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma sec_comb (J2 P I2 L ρ ℓ z T m d τb ε R2 : ℝ) (hP : 0 < P) (hm : 0 < m) (hd : 0 < d)
    (hJ2 : |J2 - ρ ^ 2 * I2| ≤ τb) (hr : |I2 / P - (1 + T * L) / m| ≤ R2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρ2 : |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d) (hLℓ : |L - ℓ| ≤ |T - z|)
    (hz : 0 ≤ z) :
    |J2 / P - (1 + z * ℓ) / d| ≤
      τb / P + R2 + 2 * ε / d * |1 + T * L| + |T - z| * (|L| + z) / d := by
  have key : J2 / P - (1 + z * ℓ) / d =
      (J2 - ρ ^ 2 * I2) / P + ρ ^ 2 * (I2 / P - (1 + T * L) / m) + (ρ ^ 2 / m - 1 / d) * (1 + T * L) +
        ((T - z) * L + z * (L - ℓ)) / d := by
    field_simp; ring
  rw [key]
  have t1 : |(J2 - ρ ^ 2 * I2) / P| ≤ τb / P := by
    rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right hJ2 hP.le
  have hρ2' : ρ ^ 2 ≤ 1 := by nlinarith
  have t2 : |ρ ^ 2 * (I2 / P - (1 + T * L) / m)| ≤ R2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    calc ρ ^ 2 * |I2 / P - (1 + T * L) / m| ≤ 1 * |I2 / P - (1 + T * L) / m| :=
          mul_le_mul_of_nonneg_right hρ2' (abs_nonneg _)
      _ ≤ R2 := by rw [one_mul]; exact hr
  have t3 : |(ρ ^ 2 / m - 1 / d) * (1 + T * L)| ≤ 2 * ε / d * |1 + T * L| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)
  have t4 : |((T - z) * L + z * (L - ℓ)) / d| ≤ |T - z| * (|L| + z) / d := by
    rw [abs_div, abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    calc |(T - z) * L + z * (L - ℓ)| ≤ |(T - z) * L| + |z * (L - ℓ)| := abs_add_le _ _
      _ = |T - z| * |L| + z * |L - ℓ| := by rw [abs_mul, abs_mul, abs_of_nonneg hz]
      _ ≤ |T - z| * |L| + z * |T - z| := by gcongr
      _ = _ := by ring
  calc _ ≤ |(J2 - ρ ^ 2 * I2) / P| + |ρ ^ 2 * (I2 / P - (1 + T * L) / m)| +
        |(ρ ^ 2 / m - 1 / d) * (1 + T * L)| + |((T - z) * L + z * (L - ℓ)) / d| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma pw (lg : ℝ) (h : 1 ≤ lg) (k : ℕ) (hk : k ≤ 9) : lg ^ k ≤ lg ^ 9 := pow_le_pow_right₀ h hk

lemma sq_facts (x : ℝ) (hx : 1 ≤ x) :
    0 < Real.sqrt x ∧ Real.sqrt x ^ 2 = x ∧ 1 ≤ Real.sqrt x ∧ Real.sqrt x ≤ x := by
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith), Real.one_le_sqrt.2 hx, ?_⟩
  rw [Real.sqrt_le_left (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ x)
  rw [mul_one] at this; rw [sq]; exact this

lemma inv_le (D q : ℝ) (hq : 0 < q) (h : 1 / q ≤ D) : 1 / D ≤ q := by
  have hD : 0 < 1 / q := by positivity
  have := one_div_le_one_div_of_le hD h
  rwa [one_div_one_div] at this

lemma basic (n d m sd sm sn : ℝ) (hn : 1 ≤ n) (hnd : n ≤ d) (hsd : sd = Real.sqrt d)
    (hsm : sm = Real.sqrt m) (hsn : sn = Real.sqrt n) (hm : d / 2 ≤ m) :
    0 < d ∧ 0 < m ∧ 0 < sd ∧ sd ^ 2 = d ∧ 1 ≤ sd ∧ sd ≤ d ∧ 0 < sm ∧ sd / 2 ≤ sm ∧
    0 < sn ∧ sn ^ 2 = n ∧ 1 ≤ sn ∧ sn ≤ n ∧ sn ≤ sd ∧ d * sd / 4 ≤ m * sm ∧
    d ^ 2 / 4 ≤ m * m ∧ d ^ 2 / 4 ≤ m ^ 2 ∧ n / m ≤ 2 ∧ d * sd ≤ d ^ 2 := by
  have hd1 : 1 ≤ d := hn.trans hnd
  obtain ⟨d1, d2, d3, d4⟩ := sq_facts d hd1
  obtain ⟨n1, n2, n3, n4⟩ := sq_facts n hn
  have hm0 : 0 < m := by linarith
  rw [← hsd] at d1 d2 d3 d4; rw [← hsn] at n1 n2 n3 n4
  have hsm0 : 0 < sm := by rw [hsm]; exact Real.sqrt_pos.2 hm0
  have hsm2 : sm ^ 2 = m := by rw [hsm]; exact Real.sq_sqrt hm0.le
  have hsmd : sd / 2 ≤ sm := by
    rw [← pow_le_pow_iff_left₀ (by linarith) hsm0.le (two_ne_zero), hsm2, div_pow, d2]; linarith
  have hsnd : sn ≤ sd := by rw [hsn, hsd]; exact Real.sqrt_le_sqrt hnd
  have h1 := mul_le_mul hm hsmd (by linarith) hm0.le
  have h2 := mul_le_mul hm hm (by linarith) hm0.le
  refine ⟨by linarith, hm0, d1, d2, d3, d4, hsm0, hsmd, n1, n2, n3, n4, hsnd, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [sq]; linarith
  · rw [div_le_iff₀ hm0]; linarith
  · rw [sq]; exact mul_le_mul_of_nonneg_left d4 (by linarith)

end RBPalg

set_option maxHeartbeats 1000000 in
open RBPalg in
theorem solution (lg n d m p z ℓ L T u c sd sm sn ρ ε K₁ Ch D P I1 I2 I4 J1 J2 J4 τb : ℝ)
    (hlg : 1 ≤ lg) (hn : 1 ≤ n) (hnd : n ≤ d)
    (hsd : sd = Real.sqrt d) (hsm : sm = Real.sqrt m) (hsn : sn = Real.sqrt n)
    (hm : d / 2 ≤ m) (hmd : m ≤ d) (hp : 1 / n ≤ p) (hD : p / 2 ≤ D)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * lg) (hℓ : |ℓ| ≤ z + 1)
    (hLℓ : |L - ℓ| ≤ |T - z|) (hLT : |L - ℓ - ℓ * (z - ℓ) * (z - T)| ≤ 10 * (1 + z + |T|) ^ 3 * (T - z) ^ 2)
    (hu : u = sd * c) (hc : |c| ≤ ε) (hε : ε = 10 * Real.sqrt (n * lg) / d)
    (hTu : |T - (z - u)| ≤ K₁ * lg ^ 3 * n / d) (hK₁ : 0 ≤ K₁) (hδ : |T - z| ≤ 1 / 4)
    (hCh : 0 ≤ Ch) (he : Ch / m ≤ D / 2) (hPD : |P - D| ≤ Ch / m)
    (hI1 : |I1 - D * L / sm| ≤ Ch / m / sm) (hI2 : |I2 - D * (1 + T * L) / m| ≤ Ch / m / m)
    (hI4 : |I4 - D * (3 + (T ^ 3 + 3 * T) * L) / m ^ 2| ≤ Ch / m / m ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρm : |ρ / sm - 1 / sd| ≤ 4 * ε / sd)
    (hρ2 : |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d)
    (hτb0 : 0 ≤ τb) (hτb : τb ≤ 2 / d ^ 20)
    (hJ1 : |J1 - ρ * I1| ≤ τb) (hJ2 : |J2 - ρ ^ 2 * I2| ≤ τb) (hJ4 : J4 ≤ I4) :
    |J1 / P - (ℓ / sd + ℓ * (z - ℓ) * c)| ≤
        2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * n / (d * sd) ∧
    |J2 / P - (1 + z * ℓ) / d| ≤ 2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * sn / (d * sd) ∧
    J4 / P ≤ 2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 / d ^ 2 := by
  obtain ⟨hd0, hm0, hsd0, hsd2, hsd1, hsdd, hsm0, hsmd, hsn0, hsn2, hsn1, hsnn, hsnd, hmsm, hmm,
    hmm2, hnm, hdsd2⟩ := basic n d m sd sm sn hn hnd hsd hsm hsn hm
  have hd1 : 1 ≤ d := hn.trans hnd
  have hn0 : 0 < n := by linarith
  have hp0 : 1 / (2 * n) ≤ D := by
    have : 1 / (2 * n) = (1 / n) / 2 := by field_simp
    linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hp0
  have hDinv : 1 / D ≤ 2 * n := inv_le D (2 * n) (by positivity) hp0
  have hP : D / 2 ≤ P := by have := (abs_le.1 hPD).1; linarith
  have hP0 : 0 < P := by linarith
  have hPinv : 1 / P ≤ 4 * n := inv_le P (4 * n) (by positivity) (by
    have : 1 / (4 * n) = (1 / (2 * n)) / 2 := by field_simp; ring
    linarith)
  -- sizes
  have hT : |T| ≤ 4 * lg := by
    have := abs_sub_abs_le_abs_sub T z
    rw [abs_of_nonneg hz0] at this; linarith
  have hL : |L| ≤ 5 * lg := by
    have := abs_sub_abs_le_abs_sub L ℓ; linarith
  have hℓ4 : |ℓ| ≤ 4 * lg := by linarith
  have hzl : |ℓ * (z - ℓ)| ≤ 28 * lg ^ 2 := by
    rw [abs_mul]
    have : |z - ℓ| ≤ 7 * lg := by
      have := abs_sub z ℓ; rw [abs_of_nonneg hz0] at this; linarith
    calc |ℓ| * |z - ℓ| ≤ (4 * lg) * (7 * lg) :=
          mul_le_mul hℓ4 this (abs_nonneg _) (by linarith)
      _ = 28 * lg ^ 2 := by ring
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεl : ε ≤ 10 * sn * lg / d := by
    rw [hε, Real.sqrt_mul hn0.le, ← hsn]
    apply div_le_div_of_nonneg_right _ hd0.le
    have h1 : Real.sqrt lg ≤ lg := by
      have := Real.sqrt_le_sqrt (le_self_pow₀ hlg two_ne_zero : lg ≤ lg ^ 2)
      rwa [Real.sqrt_sq (by linarith)] at this
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 * sn)
    linarith
  have hε2 : ε ^ 2 = 100 * (n * lg) / d ^ 2 := by
    rw [hε, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hu2 : u ^ 2 ≤ 100 * lg * n / d := by
    have hc2 : c ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [hu, mul_pow, hsd2]
    calc d * c ^ 2 ≤ d * ε ^ 2 := mul_le_mul_of_nonneg_left hc2 hd0.le
      _ = 100 * lg * n / d := by rw [hε2]; field_simp
  have hua : |u| ≤ 10 * sn * lg / sd := by
    rw [hu, abs_mul, abs_of_pos hsd0]
    calc sd * |c| ≤ sd * (10 * sn * lg / d) := mul_le_mul_of_nonneg_left (hc.trans hεl) hsd0.le
      _ = 10 * sn * lg / sd := by rw [← hsd2]; field_simp
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = K₁ * lg ^ 3 * n / d := ⟨_, rfl⟩
  rw [← hE₁] at hTu
  have hE0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  have hTz : |T - z| ≤ |u| + E₁ := by
    have : T - z = (T - (z - u)) - u := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hTz2 : (T - z) ^ 2 ≤ (200 + 2 * K₁ ^ 2) * lg ^ 6 * n / d := by
    have h1 : (T - z) ^ 2 ≤ 2 * u ^ 2 + 2 * E₁ ^ 2 := by
      calc (T - z) ^ 2 = |T - z| ^ 2 := (sq_abs _).symm
        _ ≤ (|u| + E₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hTz 2
        _ = |u| ^ 2 + 2 * |u| * E₁ + E₁ ^ 2 := by ring
        _ ≤ 2 * u ^ 2 + 2 * E₁ ^ 2 := by
          have := two_mul_le_add_sq |u| E₁
          rw [sq_abs] at this ⊢; linarith
    have h2 : E₁ ^ 2 ≤ K₁ ^ 2 * lg ^ 6 * n / d := by
      have e : E₁ ^ 2 = (K₁ ^ 2 * lg ^ 6 * n / d) * (n / d) := by rw [hE₁]; ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd0).2 hnd)
    have h3 : lg ≤ lg ^ 6 := le_self_pow₀ hlg (by norm_num)
    have h4 : 100 * lg * n / d ≤ 100 * lg ^ 6 * n / d := by gcongr
    calc (T - z) ^ 2 ≤ 2 * u ^ 2 + 2 * E₁ ^ 2 := h1
      _ ≤ 2 * (100 * lg ^ 6 * n / d) + 2 * (K₁ ^ 2 * lg ^ 6 * n / d) := by linarith
      _ = (200 + 2 * K₁ ^ 2) * lg ^ 6 * n / d := by ring
  have hA3 : (1 + z + |T|) ^ 3 ≤ 512 * lg ^ 3 := by
    have h0 : 0 ≤ 1 + z + |T| := by positivity
    calc (1 + z + |T|) ^ 3 ≤ (8 * lg) ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
      _ = 512 * lg ^ 3 := by ring
  have hdsd : d * sd ≤ d ^ 20 := hdsd2.trans (pow_le_pow_right₀ hd1 (by norm_num))
  have hτP : τb / P ≤ 8 * n / d ^ 20 := by
    calc τb / P = τb * (1 / P) := by ring
      _ ≤ (2 / d ^ 20) * (4 * n) := mul_le_mul hτb hPinv (by positivity) (by positivity)
      _ = 8 * n / d ^ 20 := by ring
  have hX0 : 0 < d * sd := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2000000 * (1 + Ch + K₁ + K₁ ^ 2) := ⟨_, rfl⟩
  rw [← hK]
  have l2 := pw lg hlg 2 (by norm_num); have l3 := pw lg hlg 3 (by norm_num)
  have l4 := pw lg hlg 4 (by norm_num); have l5 := pw lg hlg 5 (by norm_num)
  have l1 : lg ≤ lg ^ 9 := le_self_pow₀ hlg (by norm_num)
  have l0 : 1 ≤ lg ^ 9 := one_le_pow₀ hlg
  refine ⟨?_, ?_, ?_⟩
  · -- mean
    have hr := ratio P D (Ch / m) I1 L sm hD0 hPD he hI1 hsm0
    have hmc := mean_comb J1 P I1 L ρ ℓ z T u c D τb ε E₁ _ _ sm sd hP0 hsm0 hsd0 hJ1 hr hρ0 hρ1
      hρm hLT hTu hu
    refine hmc.trans ?_
    obtain ⟨X, hX⟩ : ∃ X, X = n / (d * sd) := ⟨_, rfl⟩
    have hX0' : 0 < X := by rw [hX]; positivity
    have b1 : τb / P ≤ 8 * X := by
      refine hτP.trans ?_
      rw [hX, mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) hX0 hdsd
    have b2 : 2 * (Ch / m) * (1 + |L|) / (D * sm) ≤ 96 * Ch * lg * X := by
      have hb : 2 * Ch * (1 + |L|) * (1 / D) ≤ 2 * Ch * (6 * lg) * (2 * n) := by
        apply mul_le_mul _ hDinv (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      calc 2 * (Ch / m) * (1 + |L|) / (D * sm) = 2 * Ch * (1 + |L|) * (1 / D) / (m * sm) := by
            field_simp
        _ ≤ 2 * Ch * (6 * lg) * (2 * n) / (d * sd / 4) :=
            div_le_div₀ (by positivity) hb (by positivity) hmsm
        _ = 96 * Ch * lg * X := by rw [hX]; field_simp; ring
    have b3 : 4 * ε / sd * |L| ≤ 200 * lg ^ 2 * X := by
      have h1 : 4 * ε / sd * |L| ≤ 4 * (10 * sn * lg / d) / sd * (5 * lg) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) hsd0.le) hL (abs_nonneg _)
          (by positivity)
      have e : 4 * (10 * sn * lg / d) / sd * (5 * lg) = 200 * lg ^ 2 * (sn / (d * sd)) := by
        field_simp; ring
      have h2 : sn / (d * sd) ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right hsnn hX0.le
      calc _ ≤ _ := h1
        _ = _ := e
        _ ≤ 200 * lg ^ 2 * X := mul_le_mul_of_nonneg_left h2 (by positivity)
    have b4 : (|ℓ * (z - ℓ)| * E₁ + 10 * (1 + z + |T|) ^ 3 * (T - z) ^ 2) / sd ≤
        (28 * K₁ * lg ^ 5 + 5120 * (200 + 2 * K₁ ^ 2) * lg ^ 9) * X := by
      have h1 : |ℓ * (z - ℓ)| * E₁ ≤ 28 * lg ^ 2 * E₁ := mul_le_mul_of_nonneg_right hzl hE0
      have h2 : 10 * (1 + z + |T|) ^ 3 * (T - z) ^ 2 ≤
          10 * (512 * lg ^ 3) * ((200 + 2 * K₁ ^ 2) * lg ^ 6 * n / d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA3 (by norm_num)) hTz2 (sq_nonneg _) (by positivity)
      rw [div_le_iff₀ hsd0]
      have e : (28 * K₁ * lg ^ 5 + 5120 * (200 + 2 * K₁ ^ 2) * lg ^ 9) * X * sd =
          28 * lg ^ 2 * E₁ + 10 * (512 * lg ^ 3) * ((200 + 2 * K₁ ^ 2) * lg ^ 6 * n / d) := by
        rw [hX, hE₁]; field_simp; ring
      linarith
    have b4' : (28 * K₁ * lg ^ 5 + 5120 * (200 + 2 * K₁ ^ 2) * lg ^ 9) * X ≤
        (28 * K₁ + 5120 * (200 + 2 * K₁ ^ 2)) * (lg ^ 9 * X) := by
      have h1 : 28 * K₁ * lg ^ 5 ≤ 28 * K₁ * lg ^ 9 := mul_le_mul_of_nonneg_left l5 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hX0'.le
      linarith
    have b2' : 96 * Ch * lg * X ≤ 96 * Ch * (lg ^ 9 * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 hX0'.le)
        (by positivity : (0 : ℝ) ≤ 96 * Ch)
      linarith
    have b3' : 200 * lg ^ 2 * X ≤ 200 * (lg ^ 9 * X) := by
      have := mul_le_mul_of_nonneg_right l2 hX0'.le; linarith
    have b1' : 8 * X ≤ 8 * (lg ^ 9 * X) := by
      have := mul_le_mul_of_nonneg_right l0 hX0'.le; linarith
    have e : K * lg ^ 9 * n / (d * sd) = K * (lg ^ 9 * X) := by rw [hX]; ring
    rw [e, hK]
    have h9 : 0 ≤ lg ^ 9 * X := by positivity
    have := mul_nonneg hK₁ h9; have := mul_nonneg hCh h9; have := mul_nonneg (sq_nonneg K₁) h9
    linarith
  · -- second moment
    have hr := ratio P D (Ch / m) I2 (1 + T * L) m hD0 hPD he hI2 hm0
    have hsc := sec_comb J2 P I2 L ρ ℓ z T m d τb ε _ hP0 hm0 hd0 hJ2 hr hρ0 hρ1 hρ2 hLℓ hz0
    refine hsc.trans ?_
    obtain ⟨Y, hY⟩ : ∃ Y, Y = sn / (d * sd) := ⟨_, rfl⟩
    have hY0 : 0 < Y := by rw [hY]; positivity
    have hQ2 : |1 + T * L| ≤ 21 * lg ^ 2 := by
      have h1 : |T * L| ≤ 20 * lg ^ 2 := by
        rw [abs_mul]
        calc |T| * |L| ≤ (4 * lg) * (5 * lg) := mul_le_mul hT hL (abs_nonneg _) (by linarith)
          _ = 20 * lg ^ 2 := by ring
      have h2 := abs_add_le 1 (T * L)
      rw [abs_one] at h2
      have h3 : 1 ≤ lg ^ 2 := one_le_pow₀ hlg
      linarith
    have hnd2 : n / d ^ 2 ≤ Y := by
      rw [hY, div_le_div_iff₀ (by positivity) (by positivity), ← hsn2, ← hsd2]
      have e1 : sn ^ 2 * (sd ^ 2 * sd) = sn * (sn * sd ^ 3) := by ring
      have e2 : sn * (sd ^ 2) ^ 2 = sn * (sd * sd ^ 3) := by ring
      have h2 : sn * sd ^ 3 ≤ sd * sd ^ 3 := mul_le_mul_of_nonneg_right hsnd (by positivity)
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left h2 hsn0.le
    have b1 : τb / P ≤ 8 * Y := by
      refine hτP.trans ?_
      have : n / d ^ 20 ≤ n / d ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hd1 (by norm_num))
      have e : 8 * n / d ^ 20 = 8 * (n / d ^ 20) := by ring
      linarith
    have b2 : 2 * (Ch / m) * (1 + |1 + T * L|) / (D * m) ≤ 352 * Ch * lg ^ 2 * Y := by
      have hb : 2 * Ch * (1 + |1 + T * L|) * (1 / D) ≤ 2 * Ch * (22 * lg ^ 2) * (2 * n) := by
        apply mul_le_mul _ hDinv (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h3 : 1 ≤ lg ^ 2 := one_le_pow₀ hlg
        linarith
      calc 2 * (Ch / m) * (1 + |1 + T * L|) / (D * m) =
            2 * Ch * (1 + |1 + T * L|) * (1 / D) / (m * m) := by field_simp
        _ ≤ 2 * Ch * (22 * lg ^ 2) * (2 * n) / (d ^ 2 / 4) :=
            div_le_div₀ (by positivity) hb (by positivity) hmm
        _ = 352 * Ch * lg ^ 2 * (n / d ^ 2) := by field_simp; ring
        _ ≤ 352 * Ch * lg ^ 2 * Y := mul_le_mul_of_nonneg_left hnd2 (by positivity)
    have hsd2' : sn / d ^ 2 ≤ Y := by
      rw [hY]; exact div_le_div_of_nonneg_left hsn0.le hX0 hdsd2
    have b3 : 2 * ε / d * |1 + T * L| ≤ 420 * lg ^ 3 * Y := by
      calc 2 * ε / d * |1 + T * L| ≤ 2 * (10 * sn * lg / d) / d * (21 * lg ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) hd0.le) hQ2 (abs_nonneg _)
              (by positivity)
        _ = 420 * lg ^ 3 * (sn / d ^ 2) := by field_simp; ring
        _ ≤ 420 * lg ^ 3 * Y := mul_le_mul_of_nonneg_left hsd2' (by positivity)
    have b4 : |T - z| * (|L| + z) / d ≤ 80 * lg ^ 2 * Y + 8 * K₁ * lg ^ 4 * Y := by
      have h1 : |T - z| * (|L| + z) ≤ (10 * sn * lg / sd + E₁) * (8 * lg) :=
        mul_le_mul (hTz.trans (by linarith)) (by linarith) (by positivity) (by positivity)
      have h2 : (10 * sn * lg / sd + E₁) * (8 * lg) / d =
          80 * lg ^ 2 * Y + 8 * K₁ * lg ^ 4 * (n / d ^ 2) := by
        rw [hY, hE₁]; field_simp; ring
      have h3 : 8 * K₁ * lg ^ 4 * (n / d ^ 2) ≤ 8 * K₁ * lg ^ 4 * Y :=
        mul_le_mul_of_nonneg_left hnd2 (by positivity)
      calc |T - z| * (|L| + z) / d ≤ (10 * sn * lg / sd + E₁) * (8 * lg) / d :=
            div_le_div_of_nonneg_right h1 hd0.le
        _ ≤ _ := by rw [h2]; linarith
    have a1 : 8 * Y ≤ 8 * (lg ^ 9 * Y) := by
      have := mul_le_mul_of_nonneg_right l0 hY0.le; linarith
    have a2 : 352 * Ch * lg ^ 2 * Y ≤ 352 * Ch * (lg ^ 9 * Y) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 hY0.le)
        (by positivity : (0 : ℝ) ≤ 352 * Ch)
      linarith
    have a3 : 420 * lg ^ 3 * Y ≤ 420 * (lg ^ 9 * Y) := by
      have := mul_le_mul_of_nonneg_right l3 hY0.le; linarith
    have a4 : 80 * lg ^ 2 * Y ≤ 80 * (lg ^ 9 * Y) := by
      have := mul_le_mul_of_nonneg_right l2 hY0.le; linarith
    have a5 : 8 * K₁ * lg ^ 4 * Y ≤ 8 * K₁ * (lg ^ 9 * Y) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l4 hY0.le)
        (by positivity : (0 : ℝ) ≤ 8 * K₁)
      linarith
    have e : K * lg ^ 9 * sn / (d * sd) = K * (lg ^ 9 * Y) := by rw [hY]; ring
    rw [e, hK]
    have h9 : 0 ≤ lg ^ 9 * Y := by positivity
    have := mul_nonneg hK₁ h9; have := mul_nonneg hCh h9; have := mul_nonneg (sq_nonneg K₁) h9
    linarith
  · -- fourth moment
    have hr := ratio P D (Ch / m) I4 (3 + (T ^ 3 + 3 * T) * L) (m ^ 2) hD0 hPD he hI4 (by positivity)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 + (T ^ 3 + 3 * T) * L := ⟨_, rfl⟩
    rw [← hQ] at hr
    have hQ4 : |Q| ≤ 383 * lg ^ 4 := by
      have hT3 : |T ^ 3 + 3 * T| ≤ 76 * lg ^ 3 := by
        have h1 : |T ^ 3 + 3 * T| ≤ |T| ^ 3 + 3 * |T| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h2 : |T| ^ 3 ≤ (4 * lg) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hT 3
        have h3 : lg ≤ lg ^ 3 := le_self_pow₀ hlg (by norm_num)
        have e : (4 * lg) ^ 3 = 64 * lg ^ 3 := by ring
        linarith
      have h5 : |(T ^ 3 + 3 * T) * L| ≤ 380 * lg ^ 4 := by
        rw [abs_mul]
        calc |T ^ 3 + 3 * T| * |L| ≤ (76 * lg ^ 3) * (5 * lg) :=
              mul_le_mul hT3 hL (abs_nonneg _) (by positivity)
          _ = 380 * lg ^ 4 := by ring
      have h4 : 1 ≤ lg ^ 4 := one_le_pow₀ hlg
      have h6 := abs_add_le 3 ((T ^ 3 + 3 * T) * L)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h6
      rw [hQ]; linarith
    have h1 : J4 / P ≤ I4 / P := div_le_div_of_nonneg_right hJ4 hP0.le
    have h2 : I4 / P ≤ Q / m ^ 2 + 2 * (Ch / m) * (1 + |Q|) / (D * m ^ 2) := by
      have := (abs_le.1 hr).2; linarith
    have hm2 : 0 < m ^ 2 := by positivity
    have h3 : Q / m ^ 2 ≤ (1 + |Q|) / m ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self Q]) hm2.le
    have hcm : 2 * (Ch / m) * (1 / D) ≤ 8 * Ch := by
      have h7 : 2 * (Ch / m) * (1 / D) ≤ 2 * (Ch / m) * (2 * n) :=
        mul_le_mul_of_nonneg_left hDinv (by positivity)
      have e : 2 * (Ch / m) * (2 * n) = 4 * Ch * (n / m) := by ring
      have h8 := mul_le_mul_of_nonneg_left hnm (by positivity : (0 : ℝ) ≤ 4 * Ch)
      linarith
    have h4 : 2 * (Ch / m) * (1 + |Q|) / (D * m ^ 2) ≤ 8 * Ch * (1 + |Q|) / m ^ 2 := by
      have e : 2 * (Ch / m) * (1 + |Q|) / (D * m ^ 2) = 2 * (Ch / m) * (1 / D) * (1 + |Q|) / m ^ 2 := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcm (by positivity)) hm2.le
    have h5 : (1 + |Q|) / m ^ 2 + 8 * Ch * (1 + |Q|) / m ^ 2 ≤
        (1 + 8 * Ch) * (384 * lg ^ 4) / (d ^ 2 / 4) := by
      rw [← add_div]
      apply div_le_div₀ (by positivity) _ (by positivity) hmm2
      have h4' : 1 ≤ lg ^ 4 := one_le_pow₀ hlg
      have e : 1 + |Q| + 8 * Ch * (1 + |Q|) = (1 + 8 * Ch) * (1 + |Q|) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (1 + 8 * Ch) * (384 * lg ^ 4) / (d ^ 2 / 4) ≤ K * lg ^ 9 / d ^ 2 := by
      rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity), hK]
      have h9 : 0 ≤ lg ^ 9 := by positivity
      have h10 : (1 + 8 * Ch) * (384 * lg ^ 4) * 4 ≤ (1 + 8 * Ch) * (384 * lg ^ 9) * 4 := by gcongr
      have := mul_nonneg hK₁ h9; have := mul_nonneg hCh h9; have := mul_nonneg (sq_nonneg K₁) h9
      linarith
    linarith

