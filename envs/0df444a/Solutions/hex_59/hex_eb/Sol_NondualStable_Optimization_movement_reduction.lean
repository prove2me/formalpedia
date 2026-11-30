-- Prove2me | solution 1 for NondualStable.Optimization.movement_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:27:38.201053+00:00
-- url     : https://prove2.me/submissions/424ff0d6-dacc-4610-8a84-6be92fa6d45b

import Definitions.hex_33.hex_77.Def_NSP_U2
open scoped ENNReal
open NondualStable.Optimization
namespace MRBridge
theorem lp_nonneg {d : ℕ} (q : ℝ≥0∞) (x : Vec d) : 0 ≤ lpNorm q x := by
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rcases eq_or_ne q 0 with rfl | h0
  · rw [PiLp.norm_eq_card]; positivity
  rcases eq_or_ne q ⊤ with rfl | ht
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun i => norm_nonneg _
  · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos h0 ht)]
    positivity
theorem a1_lp_neg {d : ℕ} (q : ℝ≥0∞) (x : Vec d) : lpNorm q (-x) = lpNorm q x := by
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rcases eq_or_ne q 0 with rfl | h0
  · simp [PiLp.norm_eq_card]
  rcases eq_or_ne q ⊤ with rfl | ht
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum (ENNReal.toReal_pos h0 ht)]
theorem lp_sub_comm {d : ℕ} (q : ℝ≥0∞) (x y : Vec d) : lpNorm q (x - y) = lpNorm q (y - x) := by
  rw [← neg_sub, a1_lp_neg]
theorem lp_add_le {d : ℕ} (q : ℝ≥0∞) (hq : 1 ≤ q) (x y : Vec d) :
    lpNorm q (x + y) ≤ lpNorm q x + lpNorm q y := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [WithLp.toLp_add]
  exact norm_add_le _ _
theorem lp_smul {d : ℕ} (q : ℝ≥0∞) (hq : 1 ≤ q) (c : ℝ) (x : Vec d) :
    lpNorm q (c • x) = |c| * lpNorm q x := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
theorem a1_supAbs_le {d : ℕ} (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) :
    NSI.supAbs x ≤ lpNorm r x :=
  Real.iSup_le (fun i => NSI.abs_le_lpNorm r hr x i) (lp_nonneg r x)
theorem a1_nrm_one {d : ℕ} (x : Vec d) : NSI.nrm 1 x = lpNorm 1 x := by
  rw [NSI.nrm_eq_lpNorm le_rfl x, ENNReal.ofReal_one]
theorem holder_dual {d : ℕ} (q : ℝ≥0∞) (hq : 1 ≤ q) (g w : Vec d) :
    |dotProduct g w| ≤ lpNorm (dual q) g * lpNorm q w := by
  change |NSI.dotV g w| ≤ _
  rcases eq_or_ne q ⊤ with rfl | ht
  · have hd : dual ⊤ = 1 := by simp [dual]
    rw [hd, ← a1_nrm_one]
    calc |NSI.dotV g w| ≤ NSI.nrm 1 g * NSI.supAbs w := NSI.holder_one g w
      _ ≤ NSI.nrm 1 g * lpNorm ⊤ w :=
          mul_le_mul_of_nonneg_left (a1_supAbs_le ⊤ le_top w) (NSI.nrm_nonneg 1 g)
  rcases eq_or_lt_of_le hq with h1 | h1
  · subst h1
    have hd : dual 1 = ⊤ := by simp [dual]
    rw [hd, ← a1_nrm_one]
    have hc : NSI.dotV g w = NSI.dotV w g := by
      unfold NSI.dotV; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc, mul_comm]
    calc |NSI.dotV w g| ≤ NSI.nrm 1 w * NSI.supAbs g := NSI.holder_one w g
      _ ≤ NSI.nrm 1 w * lpNorm ⊤ g :=
          mul_le_mul_of_nonneg_left (a1_supAbs_le ⊤ le_top g) (NSI.nrm_nonneg 1 w)
  · have hb : 1 < q.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).2 h1
      simpa using this
    have hbq : ENNReal.ofReal q.toReal ≤ q := ENNReal.ofReal_toReal_le
    have h := NSI.dot_le_dual q h1 hb hbq g w
    rwa [NSI.nrm_eq_lpNorm hb.le, ENNReal.ofReal_toReal ht] at h
theorem lp_mono {d : ℕ} (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p ≤ q) (x : Vec d) :
    lpNorm q x ≤ lpNorm p x := by
  rcases eq_or_ne p ⊤ with rfl | ht
  · rw [top_le_iff.mp hpq]
  · have ha : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono ht hp
      simpa using this
    have h := NSI.lpNorm_le_nrm q ha (by rw [ENNReal.ofReal_toReal ht]; exact hpq) x
    rwa [NSI.nrm_eq_lpNorm ha, ENNReal.ofReal_toReal ht] at h
theorem first_conj (q : ℝ≥0∞) (hq : 1 ≤ q) : ∀ (d N : ℕ) (G Γ : ℝ), 0 < G → 0 < Γ →
    ∀ z zh : ℕ → Vec d,
      (∀ t ≤ N, lpNorm q (zh t - z t) ≤ Γ / (16 * G)) →
      (∀ t < N, Γ / (2 * G) ≤ lpNorm q (zh (t + 1) - zh t)) →
      3 * (N : ℝ) * Γ / (8 * G) ≤ movement q N z := by
  intro d N G Γ hG hΓ z zh h1 h2
  have hterm : ∀ t ∈ Finset.range N, 3 * Γ / (8 * G) ≤ lpNorm q (z (t + 1) - z t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have e : zh (t + 1) - zh t = (zh (t + 1) - z (t + 1)) + ((z (t + 1) - z t) + (z t - zh t)) := by
      abel
    have ha := lp_add_le q hq (zh (t + 1) - z (t + 1)) ((z (t + 1) - z t) + (z t - zh t))
    have hb := lp_add_le q hq (z (t + 1) - z t) (z t - zh t)
    rw [← e] at ha
    have hc := h1 (t + 1) (by omega)
    have hd := h1 t (by omega)
    rw [lp_sub_comm q (z t) (zh t)] at hb
    have he := h2 t ht
    have e1 : Γ / (2 * G) = 4 * (Γ / (8 * G)) := by field_simp; ring
    have e2 : Γ / (16 * G) = (Γ / (8 * G)) / 2 := by field_simp; ring
    have e3 : 3 * Γ / (8 * G) = 3 * (Γ / (8 * G)) := by ring
    rw [e1] at he; rw [e2] at hc hd; rw [e3]
    linarith
  unfold movement
  calc 3 * (N : ℝ) * Γ / (8 * G) = ∑ t ∈ Finset.range N, 3 * Γ / (8 * G) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hterm
end MRBridge
open scoped ENNReal
open NondualStable.Optimization
namespace MRBridge
lemma a2_log_le (y m : ℝ) (hy : 0 < y) (hm : 0 < m) :
    Real.log y ≤ y / m + Real.log m - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hm)
  rw [Real.log_div hy.ne' hm.ne'] at h
  linarith
lemma a2_c_ge (d : ℕ) : 1 ≤ 1 + Real.log (2 * (d : ℝ) + 2) := by
  have : 0 ≤ Real.log (2 * (d : ℝ) + 2) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  linarith
lemma a2_lf_ge (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ logFactor d x := by
  unfold logFactor
  have h1 := a2_c_ge d
  have : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  linarith
lemma a2_L_bound (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k : ℕ) (d : ℕ) (n X : ℝ) (hn : 1 ≤ n)
    (hX : 0 < X) (h : n ^ ρ ≤ X * logFactor d n ^ k) :
    logFactor d n ≤ (6 + 2 / ρ + 2 * ((k : ℝ) / ρ * Real.log (2 * ((k : ℝ) + 1) / ρ))) *
      (1 + Real.log (2 * (d : ℝ) + 2) + Real.log (2 + X)) := by
  have hc1 := a2_c_ge d
  have hn0 : 0 < n := by linarith
  have hL1 : 1 ≤ logFactor d n := a2_lf_ge d hn0.le
  have hL0 : 0 < logFactor d n := by linarith
  have hLeq : logFactor d n = (1 + Real.log (2 * (d : ℝ) + 2)) + Real.log (2 + n) := rfl
  have hlog : ρ * Real.log n ≤ Real.log X + k * Real.log (logFactor d n) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn0 ρ) h
    rw [Real.log_rpow hn0, Real.log_mul hX.ne' (pow_pos hL0 k).ne', Real.log_pow] at h1
    exact h1
  have h3 : Real.log (2 + n) ≤ Real.log 3 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : 0 < 2 * ((k : ℝ) + 1) / ρ := by positivity
  have hm1 : 1 ≤ 2 * ((k : ℝ) + 1) / ρ := by
    rw [le_div_iff₀ hρ]; linarith
  have hlm : 0 ≤ Real.log (2 * ((k : ℝ) + 1) / ρ) := Real.log_nonneg hm1
  have hlam := a2_log_le (logFactor d n) (2 * ((k : ℝ) + 1) / ρ) hL0 hm0
  have e1 : ρ * (Real.log X / ρ + (k / ρ) * Real.log (logFactor d n)) =
      Real.log X + k * Real.log (logFactor d n) := by
    field_simp
  have h1 : Real.log n ≤ Real.log X / ρ + (k / ρ) * Real.log (logFactor d n) :=
    le_of_mul_le_mul_left (by rw [e1]; exact hlog) hρ
  have h2 := mul_le_mul_of_nonneg_left
    (show Real.log (logFactor d n) ≤ logFactor d n / (2 * ((k : ℝ) + 1) / ρ) +
      Real.log (2 * ((k : ℝ) + 1) / ρ) by linarith)
    (show (0 : ℝ) ≤ (k : ℝ) / ρ by positivity)
  rw [mul_add] at h2
  have e2 : (k : ℝ) / ρ * (logFactor d n / (2 * ((k : ℝ) + 1) / ρ)) =
      logFactor d n * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by
    field_simp
  have h4 : (k : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hL0.le
  have h6 : Real.log X / ρ ≤ Real.log (2 + X) / ρ :=
    div_le_div_of_nonneg_right (Real.log_le_log hX (by linarith)) hρ.le
  have hξ : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have hL2 : logFactor d n ≤ 2 * (1 + Real.log (2 * (d : ℝ) + 2)) + 2 * Real.log 3 +
      2 * (Real.log (2 + X) / ρ) +
      2 * ((k : ℝ) / ρ * Real.log (2 * ((k : ℝ) + 1) / ρ)) := by
    linarith
  set c := 1 + Real.log (2 * (d : ℝ) + 2)
  set ξ := Real.log (2 + X)
  set K0 := (k : ℝ) / ρ * Real.log (2 * ((k : ℝ) + 1) / ρ)
  have hK0 : 0 ≤ K0 := by positivity
  have hM1 : 1 ≤ c + ξ := by linarith
  have h7 : 2 * (ξ / ρ) ≤ (2 / ρ) * (c + ξ) := by
    have : 0 ≤ (2 / ρ) * c := by positivity
    have e : 2 * (ξ / ρ) = (2 / ρ) * ξ := by ring
    rw [mul_add]; linarith
  have h8 : 2 * K0 ≤ 2 * K0 * (c + ξ) := le_mul_of_one_le_right (by positivity) hM1
  have e3 : (6 + 2 / ρ + 2 * K0) * (c + ξ) = 6 * (c + ξ) + (2 / ρ) * (c + ξ) + 2 * K0 * (c + ξ) := by
    ring
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [e3]
  linarith
theorem absorb (ρ A : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1) (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (G R ε Γ : ℝ) (N : ℕ), 0 < G → 0 < R → 0 < ε → ε < Γ → 1 ≤ N →
      3 * (N : ℝ) * Γ / (8 * G) ≤ A * R * (N : ℝ) ^ (1 - ρ) * logFactor d N ^ k →
      (N : ℝ) * Γ ^ (1 / ρ) ≤
        C * (G * R) ^ (1 / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set C2 : ℝ := 6 + 2 / ρ + 2 * ((k : ℝ) / ρ * Real.log (2 * ((k : ℝ) + 1) / ρ)) with hC2
  set A' : ℝ := max 1 (8 * A / 3) with hA'
  have hA'1 : 1 ≤ A' := le_max_left _ _
  have hlA' : 0 ≤ Real.log A' := Real.log_nonneg hA'1
  have hlm : 0 ≤ Real.log (2 * ((k : ℝ) + 1) / ρ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  have hC20 : 0 ≤ C2 := by positivity
  set C3 : ℝ := C2 * (1 + Real.log A') with hC3
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨max 1 ((8 * A / 3) ^ (1 / ρ) * C3 ^ ((k : ℝ) / ρ)), le_max_left _ _, ?_⟩
  intro d G R ε Γ N hG hR hε hΓ hN h
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hΓ0 : 0 < Γ := by linarith
  set X : ℝ := 8 * A * G * R / (3 * Γ) with hXdef
  have hX : 0 < X := by positivity
  have hL1 : 1 ≤ logFactor d N := a2_lf_ge d hn0.le
  have hL0 : 0 < logFactor d N := by linarith
  have hsplit : (N : ℝ) ^ ρ * (N : ℝ) ^ (1 - ρ) = N := by
    rw [← Real.rpow_add hn0, show ρ + (1 - ρ) = 1 by ring, Real.rpow_one]
  have hP : 0 < (N : ℝ) ^ (1 - ρ) := Real.rpow_pos_of_pos hn0 _
  rw [div_le_iff₀ (by positivity)] at h
  have h' : 3 * ((N : ℝ) ^ ρ * (N : ℝ) ^ (1 - ρ)) * Γ ≤
      A * R * (N : ℝ) ^ (1 - ρ) * logFactor d N ^ k * (8 * G) := by
    rw [hsplit]; exact h
  have h'' : ((N : ℝ) ^ ρ * (3 * Γ)) * (N : ℝ) ^ (1 - ρ) ≤
      (8 * A * G * R * logFactor d N ^ k) * (N : ℝ) ^ (1 - ρ) := by
    calc ((N : ℝ) ^ ρ * (3 * Γ)) * (N : ℝ) ^ (1 - ρ)
        = 3 * ((N : ℝ) ^ ρ * (N : ℝ) ^ (1 - ρ)) * Γ := by ring
      _ ≤ A * R * (N : ℝ) ^ (1 - ρ) * logFactor d N ^ k * (8 * G) := h'
      _ = (8 * A * G * R * logFactor d N ^ k) * (N : ℝ) ^ (1 - ρ) := by ring
  have hA1 := le_of_mul_le_mul_right h'' hP
  have hstepA : (N : ℝ) ^ ρ ≤ X * logFactor d N ^ k := by
    rw [hXdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hB : (N : ℝ) = ((N : ℝ) ^ ρ) ^ (1 / ρ) := by
    rw [← Real.rpow_mul hn0.le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
  have hB2 : ((N : ℝ) ^ ρ) ^ (1 / ρ) ≤ (X * logFactor d N ^ k) ^ (1 / ρ) :=
    Real.rpow_le_rpow (by positivity) hstepA (by positivity)
  have hB3 : (X * logFactor d N ^ k) ^ (1 / ρ) =
      X ^ (1 / ρ) * logFactor d N ^ ((k : ℝ) / ρ) := by
    rw [Real.mul_rpow hX.le (by positivity), ← Real.rpow_natCast (logFactor d N) k,
      ← Real.rpow_mul hL0.le, mul_one_div]
  have hNB : (N : ℝ) ≤ X ^ (1 / ρ) * logFactor d N ^ ((k : ℝ) / ρ) := by
    calc (N : ℝ) = ((N : ℝ) ^ ρ) ^ (1 / ρ) := hB
      _ ≤ (X * logFactor d N ^ k) ^ (1 / ρ) := hB2
      _ = _ := hB3
  have hu : 0 < G * R / ε := by positivity
  have hLF1 : 1 ≤ logFactor d (G * R / ε) := a2_lf_ge d hu.le
  have hXu : X ≤ A' * (G * R / ε) := by
    have h1 : X ≤ 8 * A * G * R / (3 * ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e : 8 * A * G * R / (3 * ε) = (8 * A / 3) * (G * R / ε) := by
      field_simp
    rw [e] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)
  have h2X : 2 + X ≤ A' * (2 + G * R / ε) := by nlinarith
  have hlogX : Real.log (2 + X) ≤ Real.log A' + Real.log (2 + G * R / ε) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) h2X
  have hLFeq : logFactor d (G * R / ε) =
      (1 + Real.log (2 * (d : ℝ) + 2)) + Real.log (2 + G * R / ε) := rfl
  have hM0 : 1 + Real.log (2 * (d : ℝ) + 2) + Real.log (2 + X) ≤
      (1 + Real.log A') * logFactor d (G * R / ε) := by
    have : Real.log A' ≤ Real.log A' * logFactor d (G * R / ε) :=
      le_mul_of_one_le_right hlA' hLF1
    rw [add_mul, one_mul]; linarith
  have hLb := a2_L_bound ρ hρ0 hρ1 k d N X hn1 hX hstepA
  have hLC : logFactor d N ≤ C3 * logFactor d (G * R / ε) := by
    calc logFactor d N ≤ C2 * (1 + Real.log (2 * (d : ℝ) + 2) + Real.log (2 + X)) := hLb
      _ ≤ C2 * ((1 + Real.log A') * logFactor d (G * R / ε)) :=
          mul_le_mul_of_nonneg_left hM0 hC20
      _ = C3 * logFactor d (G * R / ε) := by rw [hC3]; ring
  have hD : logFactor d N ^ ((k : ℝ) / ρ) ≤
      C3 ^ ((k : ℝ) / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by
    rw [← Real.mul_rpow hC30 (by linarith)]
    exact Real.rpow_le_rpow hL0.le hLC (by positivity)
  have hXΓ : X * Γ = (8 * A / 3) * (G * R) := by
    rw [hXdef]; field_simp
  have e : X ^ (1 / ρ) * Γ ^ (1 / ρ) = (8 * A / 3) ^ (1 / ρ) * (G * R) ^ (1 / ρ) := by
    rw [← Real.mul_rpow hX.le hΓ0.le, hXΓ, Real.mul_rpow (by positivity) (by positivity)]
  have hXη : 0 ≤ X ^ (1 / ρ) := by positivity
  have hΓη : 0 ≤ Γ ^ (1 / ρ) := by positivity
  calc (N : ℝ) * Γ ^ (1 / ρ)
      ≤ (X ^ (1 / ρ) * logFactor d N ^ ((k : ℝ) / ρ)) * Γ ^ (1 / ρ) :=
        mul_le_mul_of_nonneg_right hNB hΓη
    _ ≤ (X ^ (1 / ρ) * (C3 ^ ((k : ℝ) / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ))) *
          Γ ^ (1 / ρ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hXη) hΓη
    _ = (X ^ (1 / ρ) * Γ ^ (1 / ρ)) * C3 ^ ((k : ℝ) / ρ) *
          logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by ring
    _ = ((8 * A / 3) ^ (1 / ρ) * C3 ^ ((k : ℝ) / ρ)) * (G * R) ^ (1 / ρ) *
          logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by rw [e]; ring
    _ ≤ max 1 ((8 * A / 3) ^ (1 / ρ) * C3 ^ ((k : ℝ) / ρ)) * (G * R) ^ (1 / ρ) *
          logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
theorem phase_bound (G R ε : ℝ) (ph : ℕ) (hG : 0 < G) (hR : 0 < R) (hε : 0 < ε)
    (h : ph = 0 ∨ ε * (8 / 7 : ℝ) ^ (ph - 1) < 2 * G * R) :
    (ph : ℝ) ≤ 1 + 8 * Real.log (2 + 2 * G * R / ε) := by
  have hq : 0 ≤ 2 * G * R / ε := by positivity
  have hl0 : 0 ≤ Real.log (2 + 2 * G * R / ε) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos ph with h0 | h0
  · subst h0; simp only [CharP.cast_eq_zero]; linarith
  rcases h with h | h
  · omega
  have hpow : (8 / 7 : ℝ) ^ (ph - 1) < 2 + 2 * G * R / ε := by
    have : (8 / 7 : ℝ) ^ (ph - 1) < 2 * G * R / ε := by
      rw [lt_div_iff₀ hε]; linarith
    linarith
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h87 : (1 : ℝ) / 8 ≤ Real.log (8 / 7) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
    norm_num at this ⊢; linarith
  have hcast : ((ph - 1 : ℕ) : ℝ) = ph - 1 := by rw [Nat.cast_sub h0]; simp
  rw [hcast] at hlog
  have hp1 : (1 : ℝ) ≤ ph := by exact_mod_cast h0
  have : ((ph : ℝ) - 1) * (1 / 8) ≤ ((ph : ℝ) - 1) * Real.log (8 / 7) :=
    mul_le_mul_of_nonneg_left h87 (by linarith)
  linarith
theorem budget (ρ A : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1) (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ B : ℝ, ∃ j : ℕ, 0 < B ∧ ∀ (d : ℕ) (G R ε : ℝ) (ph Q : ℕ), 0 < G → 0 < R → 0 < ε →
      ((Q : ℝ) - ph) * ε ^ (1 / ρ) ≤
        8 * (C * (G * R) ^ (1 / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ)) →
      (ph = 0 ∨ ε * (8 / 7 : ℝ) ^ (ph - 1) < 2 * G * R) →
      (Q : ℝ) + 1 ≤ oracleBudget B j ρ d G R ε := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  refine ⟨10 + 8 * C, ⌈(k : ℝ) / ρ⌉₊ + 1, by linarith, ?_⟩
  intro d G R ε ph Q hG hR hε hQ hph
  have hu : 0 < G * R / ε := by positivity
  have hLF : 1 ≤ logFactor d (G * R / ε) := a2_lf_ge d hu.le
  have hU : 0 ≤ (G * R / ε) ^ (1 / ρ) := by positivity
  have hGR : (G * R) ^ (1 / ρ) = (G * R / ε) ^ (1 / ρ) * ε ^ (1 / ρ) := by
    rw [← Real.mul_rpow hu.le hε.le]; congr 1; field_simp
  have hεη : 0 < ε ^ (1 / ρ) := by positivity
  have hQ' : (Q : ℝ) - ph ≤
      8 * C * (G * R / ε) ^ (1 / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) := by
    rw [hGR] at hQ
    have : ((Q : ℝ) - ph) * ε ^ (1 / ρ) ≤
        (8 * C * (G * R / ε) ^ (1 / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ)) *
          ε ^ (1 / ρ) := by
      calc ((Q : ℝ) - ph) * ε ^ (1 / ρ) ≤ _ := hQ
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hεη
  have hph' := phase_bound G R ε ph hG hR hε hph
  have hlog : Real.log (2 + 2 * G * R / ε) ≤ logFactor d (G * R / ε) := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h1 : Real.log (2 + 2 * G * R / ε) ≤ Real.log 2 + Real.log (2 + G * R / ε) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      apply Real.log_le_log (by positivity)
      have e : 2 * G * R / ε = 2 * (G * R / ε) := by ring
      rw [e]; linarith
    have hd : 0 ≤ Real.log (2 * (d : ℝ) + 2) :=
      Real.log_nonneg (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
    have hLFeq : logFactor d (G * R / ε) =
        1 + Real.log (2 * (d : ℝ) + 2) + Real.log (2 + G * R / ε) := rfl
    linarith
  have hpow1 : logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) ≤
      logFactor d (G * R / ε) ^ (⌈(k : ℝ) / ρ⌉₊ + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hLF
    push_cast
    have := Nat.le_ceil ((k : ℝ) / ρ)
    linarith
  have hpow2 : logFactor d (G * R / ε) ≤ logFactor d (G * R / ε) ^ (⌈(k : ℝ) / ρ⌉₊ + 1) :=
    le_self_pow₀ hLF (by omega)
  have hpow3 : 1 ≤ logFactor d (G * R / ε) ^ (⌈(k : ℝ) / ρ⌉₊ + 1) := one_le_pow₀ hLF
  unfold oracleBudget
  set Y := logFactor d (G * R / ε) ^ (⌈(k : ℝ) / ρ⌉₊ + 1)
  set U := (G * R / ε) ^ (1 / ρ)
  have hCU : 0 ≤ 8 * C * U := by positivity
  have h1 : 8 * C * U * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ) ≤ 8 * C * U * Y :=
    mul_le_mul_of_nonneg_left hpow1 hCU
  have h2 : 0 ≤ U * Y := by positivity
  have h3 : 0 ≤ C * Y := by positivity
  have e : (10 + 8 * C) * (1 + U) * Y = 10 * Y + 10 * (U * Y) + 8 * (C * Y) + 8 * C * U * Y := by
    ring
  rw [e]
  linarith
end MRBridge
open scoped ENNReal
open NondualStable.Optimization
namespace MRBridge
variable {d : ℕ}
lemma foldl_cut_ge (x : Vec d) : ∀ (os : List (Observation d)) (m : ℝ),
    m ≤ os.foldl (fun a b => max a (cut b x)) m ∧
    ∀ o ∈ os, cut o x ≤ os.foldl (fun a b => max a (cut b x)) m
  | [], m => by simp
  | o :: os, m => by
    obtain ⟨h1, h2⟩ := foldl_cut_ge x os (max m (cut o x))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun o' ho' => ?_⟩
    rcases List.mem_cons.mp ho' with rfl | h
    · exact le_trans (le_max_right _ _) h1
    · exact h2 o' h
lemma foldl_cut_le (x : Vec d) (v : ℝ) : ∀ (os : List (Observation d)) (m : ℝ), m ≤ v →
    (∀ o ∈ os, cut o x ≤ v) → os.foldl (fun a b => max a (cut b x)) m ≤ v
  | [], m, hm, _ => by simpa using hm
  | o :: os, m, hm, h => by
    simp only [List.foldl_cons]
    exact foldl_cut_le x v os _ (max_le hm (h o (by simp))) (fun o' ho' => h o' (by simp [ho']))
lemma cut_le_bundle {h : History d} {o : Observation d} (ho : o ∈ h) (x : Vec d) :
    cut o x ≤ bundle h x := by
  cases h with
  | nil => simp at ho
  | cons o0 os =>
    simp only [bundle]
    rcases List.mem_cons.mp ho with rfl | h
    · exact (foldl_cut_ge x os _).1
    · exact (foldl_cut_ge x os _).2 o h
lemma bundle_le {h : History d} (hne : h ≠ []) {x : Vec d} {v : ℝ}
    (hv : ∀ o ∈ h, cut o x ≤ v) : bundle h x ≤ v := by
  cases h with
  | nil => exact absurd rfl hne
  | cons o0 os =>
    simp only [bundle]
    exact foldl_cut_le x v os _ (hv o0 (by simp)) (fun o ho => hv o (by simp [ho]))
structure Hy (p q : ℝ≥0∞) (G R ε : ℝ) (f : Vec d → ℝ) (O : Oracle d) (S : ModelSolver d)
    (Pv : CenterProvider d) (ρ A : ℝ) (k : ℕ) (K : ℝ) : Prop where
  hG : 0 < G
  hR : 0 < R
  hε : 0 < ε
  hρ : 0 < ρ
  hρ1 : ρ ≤ 1
  hK0 : 0 ≤ K
  hO : ValidOracle p q G R f O
  hS : ValidModelSolver p R S
  hP : ApproximateProvider p q G R ε ρ A k O S Pv
  hold : ∀ g w : Vec d, |dotProduct g w| ≤ lpNorm (dual q) g * lpNorm q w
  first : ∀ (N : ℕ) (Γ : ℝ), 0 < Γ → ∀ z zh : ℕ → Vec d,
    (∀ t ≤ N, lpNorm q (zh t - z t) ≤ Γ / (16 * G)) →
    (∀ t < N, Γ / (2 * G) ≤ lpNorm q (zh (t + 1) - zh t)) →
    3 * (N : ℝ) * Γ / (8 * G) ≤ movement q N z
  hK : ∀ (N : ℕ) (Γ : ℝ), 1 ≤ N → ε < Γ →
    3 * (N : ℝ) * Γ / (8 * G) ≤ A * R * (N : ℝ) ^ (1 - ρ) * logFactor d N ^ k →
    (N : ℝ) * Γ ^ (1 / ρ) ≤ K
  h0 : (0 : Vec d) ∈ ball p R
  init : ∀ x ∈ ball p R, f 0 - 2 * G * R ≤ f x
def ObsOK (p q : ℝ≥0∞) (G R : ℝ) (f : Vec d → ℝ) (o : Observation d) : Prop :=
  o.point ∈ ball p R ∧ o.answer.val = f o.point ∧ lpNorm (dual q) o.answer.grad ≤ G ∧
    ∀ y ∈ ball p R, cut o y ≤ f y
lemma obs_ok {p q : ℝ≥0∞} {G R : ℝ} {f : Vec d → ℝ} {O : Oracle d}
    (hO : ValidOracle p q G R f O) (h : History d) (x : Vec d) (hx : x ∈ ball p R) :
    ObsOK p q G R f ⟨x, O h x⟩ := by
  obtain ⟨h1, h2, h3⟩ := hO h x hx
  refine ⟨hx, h1, h2, fun y hy => ?_⟩
  unfold cut; simp only; rw [h1]; exact h3 y hy
structure Base (p q : ℝ≥0∞) (G R : ℝ) (f : Vec d → ℝ) (s : BundleState d) : Prop where
  ne : s.history ≠ []
  obs : ∀ o ∈ s.history, ObsOK p q G R f o
  low : ∀ x ∈ ball p R, s.lower ≤ f x
  best : s.best ∈ ball p R
  up : s.upper = f s.best
lemma Base.bundle_le_f {p q : ℝ≥0∞} {G R : ℝ} {f : Vec d → ℝ} {s : BundleState d}
    (hB : Base p q G R f s) (x : Vec d) (hx : x ∈ ball p R) : bundle s.history x ≤ f x :=
  bundle_le hB.ne (fun o ho => (hB.obs o ho).2.2.2 x hx)
structure InPh (p q : ℝ≥0∞) (G R ε : ℝ) (f : Vec d → ℝ) (O : Oracle d) (S : ModelSolver d)
    (Pv : CenterProvider d) (ρ K : ℝ) (k : ℕ) (s : BundleState d) (φ : Phase)
    (ph n0 : ℕ) : Prop where
  hph : s.phase = some φ
  lo : φ.lower = s.lower
  up : s.upper ≤ φ.lower + φ.gap
  eps : ε < φ.gap
  pw : φ.gap * (8 / 7 : ℝ) ^ (ph - 1) ≤ 2 * G * R
  ph1 : 1 ≤ ph
  n0k : n0 < k
  st0 : (bundleRun G R ε O S Pv n0).phase = none
  st1 : activePhase (bundleRun G R ε O S Pv n0) = φ
  tr : ∀ i, n0 ≤ i → i < k → CenterQuery ε S (bundleRun G R ε O S Pv i) ∧
    activePhase (bundleRun G R ε O S Pv i) = φ ∧
    (bundleRun G R ε O S Pv (i + 1)).history = (bundleRun G R ε O S Pv i).history ++
      [⟨Pv (bundleRun G R ε O S Pv i),
        O (bundleRun G R ε O S Pv i).history (Pv (bundleRun G R ε O S Pv i))⟩] ∧
    high φ < (O (bundleRun G R ε O S Pv i).history (Pv (bundleRun G R ε O S Pv i))).val
  len : s.history.length = φ.start + (k - n0)
  cnt1 : ((k : ℝ) - n0 - 1) * φ.gap ^ (1 / ρ) ≤ K
  cnt2 : ((φ.start : ℝ) - ph) * φ.gap ^ (1 / ρ) ≤ 7 * K
  stp : k + 2 ≤ s.history.length + ph
structure OutPh (G R ρ K : ℝ) (k : ℕ) (s : BundleState d) (ph : ℕ) : Prop where
  pw : (s.upper - s.lower) * (8 / 7 : ℝ) ^ ph ≤ 2 * G * R
  cnt : ((s.history.length : ℝ) - 1 - ph) * (s.upper - s.lower) ^ (1 / ρ) ≤ 7 * K
  stp : k + 1 ≤ s.history.length + ph
def Inv (p q : ℝ≥0∞) (G R ε : ℝ) (f : Vec d → ℝ) (O : Oracle d) (S : ModelSolver d)
    (Pv : CenterProvider d) (ρ K : ℝ) (k : ℕ) (s : BundleState d) : Prop :=
  ∃ ph : ℕ, Base p q G R f s ∧
    ((s.history.length : ℝ) - 1 - ph) * ε ^ (1 / ρ) ≤ 8 * K ∧
    (ph = 0 ∨ ε * (8 / 7 : ℝ) ^ (ph - 1) < 2 * G * R) ∧
    (s.done = true → s.upper - s.lower ≤ ε) ∧
    (s.done = false → s.phase = none → OutPh G R ρ K k s ph) ∧
    (s.done = false → ∀ φ, s.phase = some φ → ∃ n0, InPh p q G R ε f O S Pv ρ K k s φ ph n0)
section steps
variable {ε : ℝ} {O : Oracle d} {S : ModelSolver d} {Pv : CenterProvider d} {s : BundleState d}
lemma step_done (h : s.done = true) : bundleStep ε O S Pv s = s := by
  unfold bundleStep; rw [if_pos h]
lemma step_fin (h1 : s.done = false) (h2 : s.phase = none ∧ s.upper - s.lower ≤ ε) :
    bundleStep ε O S Pv s = {s with done := true} := by
  unfold bundleStep; rw [if_neg (by simp [h1]), if_pos h2]
lemma step_cert (h1 : s.done = false) (h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε))
    (h3 : (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a) :
    bundleStep ε O S Pv s = {s with lower := max s.lower (S s).a, phase := none} := by
  unfold bundleStep; rw [if_neg (by simp [h1]), if_neg h2]; dsimp only; rw [if_pos h3]
lemma step_query (h1 : s.done = false) (h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε))
    (h3 : ¬ (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a) :
    bundleStep ε O S Pv s =
      { s with
        history := s.history ++ [⟨Pv s, O s.history (Pv s)⟩]
        upper := if (O s.history (Pv s)).val < s.upper then (O s.history (Pv s)).val else s.upper
        best := if (O s.history (Pv s)).val < s.upper then Pv s else s.best
        phase := if (O s.history (Pv s)).val ≤ high (activePhase s) then none
          else some (activePhase s) } := by
  unfold bundleStep; rw [if_neg (by simp [h1]), if_neg h2]; dsimp only; rw [if_neg h3]
lemma cq_of (h1 : s.done = false) (h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε))
    (h3 : ¬ (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a) : CenterQuery ε S s := by
  refine ⟨h1, ?_, lt_of_not_ge h3⟩
  by_cases hp : s.phase = none
  · right; by_contra hc; exact h2 ⟨hp, not_lt.mp hc⟩
  · left; exact hp
end steps
lemma run_succ (G R ε : ℝ) (O : Oracle d) (S : ModelSolver d) (Pv : CenterProvider d) (n : ℕ) :
    bundleRun G R ε O S Pv (n + 1) = bundleStep ε O S Pv (bundleRun G R ε O S Pv n) := by
  unfold bundleRun; rw [Function.iterate_succ_apply']
lemma arith_le {X a b C : ℝ} (h : X * b ≤ C) (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C) :
    X * a ≤ C := by
  rcases le_or_gt 0 X with hX | hX
  · nlinarith
  · nlinarith
lemma end_arith {Γ g K N : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 7 / 8 * Γ) (hN : N * Γ ≤ 8 * K)
    (hK : 0 ≤ K) : N * g ≤ 7 * K := by
  rcases le_or_gt 0 N with h | h
  · nlinarith
  · nlinarith
lemma rp_mono {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ (1 / ρ) ≤ y ^ (1 / ρ) :=
  Real.rpow_le_rpow hx hxy (by positivity)
lemma rp_shrink {ρ g Γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 7 / 8 * Γ) :
    g ^ (1 / ρ) ≤ 7 / 8 * Γ ^ (1 / ρ) := by
  have hΓ : 0 ≤ Γ := by linarith
  calc g ^ (1 / ρ) ≤ (7 / 8 * Γ) ^ (1 / ρ) := rp_mono hρ hg0 hg
    _ = (7 / 8 : ℝ) ^ (1 / ρ) * Γ ^ (1 / ρ) := Real.mul_rpow (by norm_num) hΓ
    _ ≤ (7 / 8 : ℝ) ^ (1 : ℝ) * Γ ^ (1 / ρ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΓ _)
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        rw [le_div_iff₀ hρ]; linarith
    _ = 7 / 8 * Γ ^ (1 / ρ) := by rw [Real.rpow_one]
lemma pw_step {g Γ M : ℝ} {ph : ℕ} (hph : 1 ≤ ph) (hg : g ≤ 7 / 8 * Γ)
    (hpw : Γ * (8 / 7 : ℝ) ^ (ph - 1) ≤ M) : g * (8 / 7 : ℝ) ^ ph ≤ M := by
  obtain ⟨m, rfl⟩ : ∃ m, ph = m + 1 := ⟨ph - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpw
  have hX : (0 : ℝ) < (8 / 7 : ℝ) ^ m := by positivity
  rw [pow_succ]
  calc g * ((8 / 7) ^ m * (8 / 7)) ≤ (7 / 8 * Γ) * ((8 / 7) ^ m * (8 / 7)) := by gcongr
    _ = Γ * (8 / 7 : ℝ) ^ m := by ring
    _ ≤ M := hpw
section main
variable {p q : ℝ≥0∞} {G R ε : ℝ} {f : Vec d → ℝ} {O : Oracle d} {S : ModelSolver d}
  {Pv : CenterProvider d} {ρ A : ℝ} {k : ℕ} {K : ℝ}
lemma prov_apply (H : Hy p q G R ε f O S Pv ρ A k K) {m n0 : ℕ} {φ : Phase}
    (hst0 : (bundleRun G R ε O S Pv n0).phase = none)
    (hst1 : activePhase (bundleRun G R ε O S Pv n0) = φ) (hn0 : n0 ≤ m)
    (htr : ∀ i, n0 ≤ i → i < m → CenterQuery ε S (bundleRun G R ε O S Pv i) ∧
      activePhase (bundleRun G R ε O S Pv i) = φ ∧
      (bundleRun G R ε O S Pv (i + 1)).history = (bundleRun G R ε O S Pv i).history ++
        [⟨Pv (bundleRun G R ε O S Pv i),
          O (bundleRun G R ε O S Pv i).history (Pv (bundleRun G R ε O S Pv i))⟩] ∧
      high φ < (O (bundleRun G R ε O S Pv i).history (Pv (bundleRun G R ε O S Pv i))).val)
    (hcq : CenterQuery ε S (bundleRun G R ε O S Pv m))
    (ham : activePhase (bundleRun G R ε O S Pv m) = φ) (heps : ε < φ.gap) :
    Pv (bundleRun G R ε O S Pv m) ∈ ball p R ∧ ((m : ℝ) - n0) * φ.gap ^ (1 / ρ) ≤ K := by
  have hP := H.hP n0
  simp only [Nat.add_zero] at hP
  obtain ⟨z, hz⟩ := hP hst0
  have hcond : ∀ t ≤ m - n0, CenterQuery ε S (bundleRun G R ε O S Pv (n0 + t)) ∧
      activePhase (bundleRun G R ε O S Pv (n0 + t)) = activePhase (bundleRun G R ε O S Pv n0) := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · obtain ⟨a1, a2, -⟩ := htr (n0 + t) (by omega) (by omega)
      exact ⟨a1, by rw [a2, hst1]⟩
    · have : n0 + t = m := by omega
      rw [this]; exact ⟨hcq, by rw [ham, hst1]⟩
  obtain ⟨hA, hM⟩ := hz (m - n0) hcond
  have hmN : n0 + (m - n0) = m := by omega
  have hball : ∀ t ≤ m - n0, Pv (bundleRun G R ε O S Pv (n0 + t)) ∈ ball p R :=
    fun t ht => (hA t ht).2.1.1
  refine ⟨by rw [← hmN]; exact hball _ le_rfl, ?_⟩
  have hcast : (m : ℝ) - n0 = ((m - n0 : ℕ) : ℝ) := by rw [Nat.cast_sub hn0]
  rw [hcast]
  rcases Nat.eq_zero_or_pos (m - n0) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact H.hK0
  have hΓ : 0 < φ.gap := lt_trans H.hε heps
  have hG := H.hG
  have hsep : ∀ t < m - n0, φ.gap / (2 * G) ≤
      lpNorm q ((fun t => Pv (bundleRun G R ε O S Pv (n0 + t))) (t + 1) -
        (fun t => Pv (bundleRun G R ε O S Pv (n0 + t))) t) := by
    intro t ht
    simp only
    obtain ⟨-, -, hh, hhi⟩ := htr (n0 + t) (by omega) (by omega)
    have hap1 : activePhase (bundleRun G R ε O S Pv (n0 + t + 1)) = φ := by
      rcases lt_or_eq_of_le (show n0 + t + 1 ≤ m by omega) with hlt | heq
      · exact (htr (n0 + t + 1) (by omega) hlt).2.1
      · rw [heq]; exact ham
    have hlev := (hA (t + 1) (by omega)).2.1
    rw [show n0 + (t + 1) = n0 + t + 1 by omega] at hlev ⊢
    obtain ⟨-, hb⟩ := hlev
    rw [hap1, hh] at hb
    have hc := cut_le_bundle (h := (bundleRun G R ε O S Pv (n0 + t)).history ++
      [⟨Pv (bundleRun G R ε O S Pv (n0 + t)), O (bundleRun G R ε O S Pv (n0 + t)).history
        (Pv (bundleRun G R ε O S Pv (n0 + t)))⟩])
      (o := ⟨Pv (bundleRun G R ε O S Pv (n0 + t)), O (bundleRun G R ε O S Pv (n0 + t)).history
        (Pv (bundleRun G R ε O S Pv (n0 + t)))⟩) (by simp) (Pv (bundleRun G R ε O S Pv (n0 + t + 1)))
    have hzt : Pv (bundleRun G R ε O S Pv (n0 + t)) ∈ ball p R := hball t (by omega)
    have hg := (H.hO (bundleRun G R ε O S Pv (n0 + t)).history _ hzt).2.1
    have hd := H.hold (O (bundleRun G R ε O S Pv (n0 + t)).history
      (Pv (bundleRun G R ε O S Pv (n0 + t)))).grad
      (Pv (bundleRun G R ε O S Pv (n0 + t + 1)) - Pv (bundleRun G R ε O S Pv (n0 + t)))
    unfold cut at hc; simp only at hc
    unfold high at hhi; unfold low at hb
    have hNw := lp_nonneg q (Pv (bundleRun G R ε O S Pv (n0 + t + 1)) -
      Pv (bundleRun G R ε O S Pv (n0 + t)))
    have hmul := mul_le_mul_of_nonneg_right hg hNw
    rw [div_le_iff₀ (by positivity)]
    have h1 := (abs_le.mp hd).1
    nlinarith
  have hmov := H.first (m - n0) φ.gap hΓ z (fun t => Pv (bundleRun G R ε O S Pv (n0 + t)))
    (fun t ht => by have := (hA t ht).2.2; rw [hst1] at this; exact this) hsep
  exact H.hK (m - n0) φ.gap hpos heps (le_trans hmov (hM hpos))
lemma step_query' (H : Hy p q G R ε f O S Pv ρ A k K) {s : BundleState d}
    (h1 : s.done = false) (h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε))
    (h3 : ¬ (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a)
    (hB : Base p q G R f s) (hz : Pv s ∈ ball p R) :
    Base p q G R f (bundleStep ε O S Pv s) ∧
    (bundleStep ε O S Pv s).history = s.history ++ [⟨Pv s, O s.history (Pv s)⟩] ∧
    (bundleStep ε O S Pv s).lower = s.lower ∧
    (bundleStep ε O S Pv s).upper ≤ s.upper ∧
    (bundleStep ε O S Pv s).upper ≤ (O s.history (Pv s)).val ∧
    (bundleStep ε O S Pv s).done = false ∧
    (bundleStep ε O S Pv s).phase = (if (O s.history (Pv s)).val ≤ high (activePhase s) then none
      else some (activePhase s)) := by
  rw [step_query h1 h2 h3]
  have hv := (H.hO s.history (Pv s) hz).1
  refine ⟨⟨by simp, ?_, hB.low, ?_, ?_⟩, rfl, rfl, ?_, ?_, h1, rfl⟩
  · intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact hB.obs o h
    · rw [List.mem_singleton] at h; subst h; exact obs_ok H.hO _ _ hz
  · show (if _ then _ else _) ∈ _
    split_ifs
    · exact hz
    · exact hB.best
  · show (if _ then _ else _) = f (if _ then _ else _)
    split_ifs
    · exact hv
    · exact hB.up
  · show (if _ then _ else _) ≤ _
    split_ifs with h
    · exact h.le
    · exact le_rfl
  · show (if _ then _ else _) ≤ _
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
lemma step_cert' {s : BundleState d} (h1 : s.done = false)
    (h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε))
    (h3 : (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a)
    (hB : Base p q G R f s) (hca : ∀ x ∈ ball p R, (S s).a ≤ f x) :
    Base p q G R f (bundleStep ε O S Pv s) ∧
    (bundleStep ε O S Pv s).history = s.history ∧
    (bundleStep ε O S Pv s).lower = max s.lower (S s).a ∧
    (bundleStep ε O S Pv s).upper = s.upper ∧
    (bundleStep ε O S Pv s).done = false ∧
    (bundleStep ε O S Pv s).phase = none := by
  rw [step_cert h1 h2 h3]
  exact ⟨⟨hB.ne, hB.obs, fun x hx => max_le (hB.low x hx) (hca x hx), hB.best, hB.up⟩,
    rfl, rfl, rfl, h1, rfl⟩
lemma gap_nonneg {s : BundleState d} (hB : Base p q G R f s) : 0 ≤ s.upper - s.lower := by
  have := hB.low _ hB.best; rw [← hB.up] at this; linarith
lemma init_inv (H : Hy p q G R ε f O S Pv ρ A k K) :
    Inv p q G R ε f O S Pv ρ K 0 (bundleRun G R ε O S Pv 0) := by
  show Inv p q G R ε f O S Pv ρ K 0 (bundleInit G R O)
  have hv := (H.hO [] 0 H.h0).1
  refine ⟨0, ⟨by simp [bundleInit], ?_, ?_, H.h0, hv⟩, ?_, Or.inl rfl,
    fun h => absurd h (by simp [bundleInit]), fun _ _ => ⟨?_, ?_, ?_⟩,
    fun _ φ h => absurd h (by simp [bundleInit])⟩
  · intro o ho
    simp only [bundleInit, List.mem_singleton] at ho
    subst ho; exact obs_ok H.hO _ _ H.h0
  · intro x hx
    show (O [] 0).val - 2 * G * R ≤ f x
    rw [hv]; exact H.init x hx
  · show (((([⟨0, O [] 0⟩] : History d)).length : ℝ) - 1 - ((0 : ℕ) : ℝ)) * ε ^ (1 / ρ) ≤ 8 * K
    simp; exact H.hK0
  · show ((O [] 0).val - ((O [] 0).val - 2 * G * R)) * (8 / 7 : ℝ) ^ 0 ≤ 2 * G * R
    simp
  · show (((([⟨0, O [] 0⟩] : History d)).length : ℝ) - 1 - ((0 : ℕ) : ℝ)) *
      ((O [] 0).val - ((O [] 0).val - 2 * G * R)) ^ (1 / ρ) ≤ 7 * K
    simp; exact H.hK0
  · show 0 + 1 ≤ ([⟨0, O [] 0⟩] : History d).length + 0
    simp
lemma step_inv (H : Hy p q G R ε f O S Pv ρ A k K) (m : ℕ)
    (hinv : Inv p q G R ε f O S Pv ρ K m (bundleRun G R ε O S Pv m)) :
    Inv p q G R ε f O S Pv ρ K (m + 1) (bundleRun G R ε O S Pv (m + 1)) := by
  obtain ⟨ph, hB, hG1, hG2, hdn, hout, hin⟩ := hinv
  have hε := H.hε
  have hK0 := H.hK0
  have hρ := H.hρ
  have hρ1 := H.hρ1
  have heη : 0 ≤ ε ^ (1 / ρ) := Real.rpow_nonneg hε.le _
  have hrs := run_succ G R ε O S Pv m
  rw [hrs]
  set s := bundleRun G R ε O S Pv m with hs
  by_cases h1' : s.done = true
  · rw [step_done h1']
    exact ⟨ph, hB, hG1, hG2, hdn, fun h => absurd h (by simp [h1']),
      fun h => absurd h (by simp [h1'])⟩
  have h1 : s.done = false := by simpa using h1'
  by_cases h2 : s.phase = none ∧ s.upper - s.lower ≤ ε
  · rw [step_fin h1 h2]
    exact ⟨ph, ⟨hB.ne, hB.obs, hB.low, hB.best, hB.up⟩, hG1, hG2, fun _ => h2.2,
      fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  cases hphs : s.phase with
  | none =>
    obtain ⟨hpw, hcnt, hstp⟩ := hout h1 hphs
    have hact : activePhase s = ⟨s.lower, s.upper - s.lower, s.history.length⟩ := by
      simp [activePhase, hphs]
    have hgε : ε < s.upper - s.lower := by
      by_contra hc; exact h2 ⟨hphs, not_lt.mp hc⟩
    have hg0 : 0 ≤ s.upper - s.lower := by linarith
    have hgη : 0 ≤ (s.upper - s.lower) ^ (1 / ρ) := Real.rpow_nonneg hg0 _
    have hX : (0 : ℝ) < (8 / 7 : ℝ) ^ ph := by positivity
    have hG2' : ε * (8 / 7 : ℝ) ^ (ph + 1 - 1) < 2 * G * R := by
      rw [Nat.add_sub_cancel]
      calc ε * (8 / 7 : ℝ) ^ ph < (s.upper - s.lower) * (8 / 7) ^ ph :=
            mul_lt_mul_of_pos_right hgε hX
        _ ≤ 2 * G * R := hpw
    by_cases h3 : (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a
    · have hcert := H.hS s hB.ne (by rw [hact]; simp only; linarith)
      have hca : ∀ x ∈ ball p R, (S s).a ≤ f x :=
        fun x hx => le_trans (hcert.2.1 x hx) (hB.bundle_le_f x hx)
      obtain ⟨hB', thist, tlow, tup, tdone, tph⟩ := step_cert' (O := O) (Pv := Pv) h1 h2 h3 hB hca
      rw [hact] at h3; simp only at h3
      have hg'0 := gap_nonneg hB'
      rw [tlow, tup] at hg'0
      have hg'le : s.upper - max s.lower (S s).a ≤ 7 / 8 * (s.upper - s.lower) := by
        have := le_max_right s.lower (S s).a; linarith
      refine ⟨ph + 1, hB', ?_, Or.inr hG2', fun h => absurd h (by simp [tdone]),
        fun _ _ => ⟨?_, ?_, ?_⟩, fun _ φ h => absurd h (by simp [tph])⟩
      · rw [thist]; push_cast; nlinarith
      · rw [tlow, tup]
        exact pw_step (by omega) hg'le (by rw [Nat.add_sub_cancel]; exact hpw)
      · rw [thist, tlow, tup]
        have hm := rp_mono hρ hg'0 (show s.upper - max s.lower (S s).a ≤ s.upper - s.lower by
          have := le_max_left s.lower (S s).a; linarith)
        have h' : ((s.history.length : ℝ) - 1 - ph - 1) * (s.upper - s.lower) ^ (1 / ρ) ≤ 7 * K := by
          nlinarith
        have := arith_le h' (Real.rpow_nonneg hg'0 _) hm (by linarith)
        push_cast
        have e : (s.history.length : ℝ) - 1 - (ph + 1) = (s.history.length : ℝ) - 1 - ph - 1 := by
          ring
        rw [e]; exact this
      · rw [thist]; omega
    · have hcq := cq_of h1 h2 h3
      have hpa := prov_apply H (m := m) (n0 := m) (φ := activePhase s) hphs rfl le_rfl
        (fun i hi1 hi2 => absurd hi2 (by omega)) hcq rfl (by rw [hact]; exact hgε)
      obtain ⟨hB', thist, tlow, tup1, tup2, tdone, tph⟩ := step_query' H h1 h2 h3 hB hpa.1
      have tlen : (bundleStep ε O S Pv s).history.length = s.history.length + 1 := by rw [thist]; simp
      have hg'0 := gap_nonneg hB'
      rw [tlow] at hg'0
      have hG1' : (((bundleStep ε O S Pv s).history.length : ℝ) - 1 - ((ph + 1 : ℕ) : ℝ)) * ε ^ (1 / ρ) ≤ 8 * K := by
        rw [tlen]; push_cast
        have e : (s.history.length : ℝ) + 1 - 1 - (ph + 1) = (s.history.length : ℝ) - 1 - ph := by
          ring
        rw [e]; exact hG1
      by_cases hc : (O s.history (Pv s)).val ≤ high (activePhase s)
      · rw [if_pos hc] at tph
        rw [hact] at hc; unfold high at hc; simp only at hc
        have hg'le : (bundleStep ε O S Pv s).upper - s.lower ≤ 7 / 8 * (s.upper - s.lower) := by linarith
        refine ⟨ph + 1, hB', hG1', Or.inr hG2', fun h => absurd h (by simp [tdone]),
          fun _ _ => ⟨?_, ?_, ?_⟩, fun _ φ h => absurd h (by simp [tph])⟩
        · rw [tlow]
          exact pw_step (by omega) hg'le (by rw [Nat.add_sub_cancel]; exact hpw)
        · rw [tlow, tlen]
          have hm := rp_mono hρ hg'0 (show (bundleStep ε O S Pv s).upper - s.lower ≤ s.upper - s.lower by linarith)
          have := arith_le hcnt (Real.rpow_nonneg hg'0 _) hm (by linarith)
          push_cast
          have e : (s.history.length : ℝ) + 1 - 1 - (ph + 1) = (s.history.length : ℝ) - 1 - ph := by
            ring
          rw [e]; exact this
        · rw [tlen]; omega
      · rw [if_neg hc] at tph
        refine ⟨ph + 1, hB', hG1', Or.inr hG2', fun h => absurd h (by simp [tdone]),
          fun _ h => absurd h (by simp [tph]), fun _ φ hφ => ⟨m, ?_⟩⟩
        rw [tph] at hφ
        have hφe : activePhase s = φ := Option.some_injective _ hφ
        subst hφe
        refine ⟨tph, ?_, ?_, ?_, ?_, by omega, by omega, hphs, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tlow, hact]
        · rw [hact]; simp only; linarith
        · rw [hact]; exact hgε
        · rw [hact, Nat.add_sub_cancel]; exact hpw
        · intro i hi1 hi2
          have hi : i = m := by omega
          subst hi
          refine ⟨hcq, rfl, ?_, lt_of_not_ge hc⟩
          rw [hrs]; exact thist
        · rw [tlen, hact]; simp only; omega
        · push_cast; simp only [add_sub_cancel_left, sub_self, zero_mul]; exact hK0
        · rw [hact]; simp only
          have e : (s.history.length : ℝ) - ((ph + 1 : ℕ) : ℝ) = (s.history.length : ℝ) - 1 - ph := by
            push_cast; ring
          rw [e]; exact hcnt
        · rw [tlen]; omega
  | some φ =>
    obtain ⟨n0, hI⟩ := hin h1 φ hphs
    have hact : activePhase s = φ := by simp [activePhase, hphs]
    have hΓ0 : 0 < φ.gap := lt_trans hε hI.eps
    have hΓη : 0 ≤ φ.gap ^ (1 / ρ) := Real.rpow_nonneg hΓ0.le _
    have hlenR : (s.history.length : ℝ) = φ.start + m - n0 := by
      rw [hI.len, Nat.cast_add, Nat.cast_sub hI.n0k.le]; ring
    have hcnt8 : ((s.history.length : ℝ) - 1 - ph) * φ.gap ^ (1 / ρ) ≤ 8 * K := by
      have e : ((s.history.length : ℝ) - 1 - ph) * φ.gap ^ (1 / ρ) =
          ((φ.start : ℝ) - ph) * φ.gap ^ (1 / ρ) + ((m : ℝ) - n0 - 1) * φ.gap ^ (1 / ρ) := by
        rw [hlenR]; ring
      rw [e]; linarith [hI.cnt1, hI.cnt2]
    by_cases h3 : (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a
    · have hcert := H.hS s hB.ne (by rw [hact]; exact hΓ0)
      have hca : ∀ x ∈ ball p R, (S s).a ≤ f x :=
        fun x hx => le_trans (hcert.2.1 x hx) (hB.bundle_le_f x hx)
      obtain ⟨hB', thist, tlow, tup, tdone, tph⟩ := step_cert' (O := O) (Pv := Pv) h1 h2 h3 hB hca
      rw [hact] at h3
      have hg'0 := gap_nonneg hB'
      rw [tlow, tup] at hg'0
      have hg'le : s.upper - max s.lower (S s).a ≤ 7 / 8 * φ.gap := by
        have := le_max_right s.lower (S s).a; have := hI.up; linarith
      refine ⟨ph, hB', by rw [thist]; exact hG1, hG2, fun h => absurd h (by simp [tdone]),
        fun _ _ => ⟨?_, ?_, ?_⟩, fun _ φ' h => absurd h (by simp [tph])⟩
      · rw [tlow, tup]; exact pw_step hI.ph1 hg'le hI.pw
      · rw [thist, tlow, tup]
        exact end_arith (Real.rpow_nonneg hg'0 _) (rp_shrink hρ hρ1 hg'0 hg'le) hcnt8 hK0
      · rw [thist]; have := hI.stp; omega
    · have hcq := cq_of h1 h2 h3
      have hpa := prov_apply H hI.st0 hI.st1 hI.n0k.le hI.tr hcq hact hI.eps
      obtain ⟨hB', thist, tlow, tup1, tup2, tdone, tph⟩ := step_query' H h1 h2 h3 hB hpa.1
      have tlen : (bundleStep ε O S Pv s).history.length = s.history.length + 1 := by rw [thist]; simp
      have hcnt8' : ((s.history.length : ℝ) - ph) * φ.gap ^ (1 / ρ) ≤ 8 * K := by
        have e : ((s.history.length : ℝ) - ph) * φ.gap ^ (1 / ρ) =
            ((φ.start : ℝ) - ph) * φ.gap ^ (1 / ρ) + ((m : ℝ) - n0) * φ.gap ^ (1 / ρ) := by
          rw [hlenR]; ring
        rw [e]; linarith [hI.cnt2, hpa.2]
      have hepsη : ε ^ (1 / ρ) ≤ φ.gap ^ (1 / ρ) := rp_mono hρ hε.le hI.eps.le
      have hG1' : (((bundleStep ε O S Pv s).history.length : ℝ) - 1 - ph) * ε ^ (1 / ρ) ≤ 8 * K := by
        rw [tlen]; push_cast
        have e : (s.history.length : ℝ) + 1 - 1 - ph = (s.history.length : ℝ) - ph := by ring
        rw [e]; exact arith_le hcnt8' heη hepsη (by linarith)
      have hg'0 := gap_nonneg hB'
      rw [tlow] at hg'0
      by_cases hc : (O s.history (Pv s)).val ≤ high (activePhase s)
      · rw [if_pos hc] at tph
        rw [hact] at hc; unfold high at hc
        have hg'le : (bundleStep ε O S Pv s).upper - s.lower ≤ 7 / 8 * φ.gap := by
          have := hI.lo; linarith
        refine ⟨ph, hB', hG1', hG2, fun h => absurd h (by simp [tdone]),
          fun _ _ => ⟨?_, ?_, ?_⟩, fun _ φ' h => absurd h (by simp [tph])⟩
        · rw [tlow]; exact pw_step hI.ph1 hg'le hI.pw
        · rw [tlow, tlen]; push_cast
          have e : (s.history.length : ℝ) + 1 - 1 - ph = (s.history.length : ℝ) - ph := by ring
          rw [e]
          exact end_arith (Real.rpow_nonneg hg'0 _) (rp_shrink hρ hρ1 hg'0 hg'le) hcnt8' hK0
        · rw [tlen]; have := hI.stp; omega
      · rw [if_neg hc, hact] at tph
        refine ⟨ph, hB', hG1', hG2, fun h => absurd h (by simp [tdone]),
          fun _ h => absurd h (by simp [tph]), fun _ φ' hφ => ⟨n0, ?_⟩⟩
        rw [tph] at hφ
        have hφe : φ = φ' := Option.some_injective _ hφ
        subst hφe
        rw [hact] at hc
        refine ⟨tph, by rw [tlow]; exact hI.lo, le_trans tup1 hI.up, hI.eps, hI.pw, hI.ph1,
          by have := hI.n0k; omega, hI.st0, hI.st1, ?_, ?_, ?_, hI.cnt2, ?_⟩
        · intro i hi1 hi2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | heq
          · exact hI.tr i hi1 hlt
          · subst heq
            refine ⟨hcq, hact, ?_, lt_of_not_ge hc⟩
            rw [hrs]; exact thist
        · rw [tlen, hI.len]; have := hI.n0k; omega
        · push_cast
          have e : (m : ℝ) + 1 - n0 - 1 = (m : ℝ) - n0 := by ring
          rw [e]; exact hpa.2
        · rw [tlen]; have := hI.stp; omega
theorem ac_trace (H : Hy p q G R ε f O S Pv ρ A k K) :
    ∃ n ph : ℕ, (bundleRun G R ε O S Pv n).done = true ∧
      CertifiedOutput p R ε f (bundleRun G R ε O S Pv n) ∧
      (∀ o ∈ (bundleRun G R ε O S Pv n).history, o.point ∈ ball p R) ∧
      (bundleRun G R ε O S Pv n).history ≠ [] ∧
      (((bundleRun G R ε O S Pv n).history.length : ℝ) - 1 - ph) * ε ^ (1 / ρ) ≤ 8 * K ∧
      (ph = 0 ∨ ε * (8 / 7 : ℝ) ^ (ph - 1) < 2 * G * R) := by
  have hall : ∀ m, Inv p q G R ε f O S Pv ρ K m (bundleRun G R ε O S Pv m) := by
    intro m
    induction m with
    | zero => exact init_inv H
    | succ m ih => exact step_inv H m ih
  have hε := H.hε
  have hG := H.hG
  have hR := H.hR
  have hK0 := H.hK0
  have heη : 0 < ε ^ (1 / ρ) := Real.rpow_pos_of_pos hε _
  set n := ⌈4 + 28 * G * R / ε + 8 * K / ε ^ (1 / ρ)⌉₊ with hn
  obtain ⟨ph, hB, hG1, hG2, hdn, hout, hin⟩ := hall n
  have hph : (ph : ℝ) ≤ 1 + 14 * G * R / ε := by
    have hle : (ph : ℝ) ≤ ((ph - 1 : ℕ) : ℝ) + 1 := by
      have : ph ≤ (ph - 1) + 1 := by omega
      exact_mod_cast this
    rcases hG2 with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero]; positivity
    · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 7 by norm_num) (ph - 1)
      rw [show (1 : ℝ) + 1 / 7 = 8 / 7 by norm_num] at hb
      have h2 : ((ph - 1 : ℕ) : ℝ) * ε < 14 * G * R := by nlinarith
      have h3 : ((ph - 1 : ℕ) : ℝ) < 14 * G * R / ε := by rwa [lt_div_iff₀ hε]
      linarith
  have hQ : ((bundleRun G R ε O S Pv n).history.length : ℝ) - 1 - ph ≤ 8 * K / ε ^ (1 / ρ) := by
    rw [le_div_iff₀ heη]; exact hG1
  have hnn : 4 + 28 * G * R / ε + 8 * K / ε ^ (1 / ρ) ≤ (n : ℝ) := Nat.le_ceil _
  have hdone : (bundleRun G R ε O S Pv n).done = true := by
    by_contra hc
    have h1 : (bundleRun G R ε O S Pv n).done = false := by simpa using hc
    have hst : n + 1 ≤ (bundleRun G R ε O S Pv n).history.length + ph := by
      cases hp : (bundleRun G R ε O S Pv n).phase with
      | none => exact (hout h1 hp).stp
      | some φ =>
        obtain ⟨n0, hI⟩ := hin h1 φ hp
        have := hI.stp; omega
    have hst' : (n : ℝ) + 1 ≤ ((bundleRun G R ε O S Pv n).history.length : ℝ) + ph := by
      exact_mod_cast hst
    have : 28 * G * R / ε = 2 * (14 * G * R / ε) := by ring
    linarith
  refine ⟨n, ph, hdone, ⟨hB.best, hB.up, hB.low, ?_⟩, fun o ho => (hB.obs o ho).1, hB.ne, hG1,
    hG2⟩
  have := hdn hdone
  rw [← hB.up]; linarith
end main
end MRBridge
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization
theorem MRBridge.approx_centers_main (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p ≤ q)
    (ρ A : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1) (hA : 0 < A) (k : ℕ) :
    (∀ (d N : ℕ) (G Γ : ℝ), 0 < G → 0 < Γ →
      ∀ z zh : ℕ → Vec d,
      (∀ t ≤ N, lpNorm q (zh t - z t) ≤ Γ / (16 * G)) →
      (∀ t < N, Γ / (2 * G) ≤ lpNorm q (zh (t + 1) - zh t)) →
      3 * (N : ℝ) * Γ / (8 * G) ≤ movement q N z) ∧
    ∃ B : ℝ, ∃ j : ℕ, 0 < B ∧
      ∀ d : ℕ, 0 < d → ∀ G R ε : ℝ, 0 < G → 0 < R → 0 < ε →
      ∀ f : Vec d → ℝ, Objective q G f → ∀ O : Oracle d, ValidOracle p q G R f O →
      ∀ S : ModelSolver d, ValidModelSolver p R S →
      ∀ P : CenterProvider d,
      ApproximateProvider p q G R ε ρ A k O S P →
      ∃ n : ℕ,
        let s := bundleRun G R ε O S P n
        s.done = true ∧ CertifiedOutput p R ε f s ∧
        (s.history.length : ℝ) ≤ oracleBudget B j ρ d G R ε ∧
        ∀ o ∈ s.history, o.point ∈ ball p R := by
  have hq : 1 ≤ q := le_trans hp hpq
  refine ⟨fun d N G Γ hG hΓ z zh h1 h2 => MRBridge.first_conj q hq d N G Γ hG hΓ z zh h1 h2, ?_⟩
  obtain ⟨C, hC1, hC⟩ := MRBridge.absorb ρ A hρ hA k
  obtain ⟨B, j, hB, hBud⟩ := MRBridge.budget ρ A hρ k C hC1
  refine ⟨B, j, hB, fun d hd G R ε hG hR hε f hf O hO S hS P hP => ?_⟩
  have hL : 1 ≤ logFactor d (G * R / ε) := MRBridge.a2_lf_ge d (by positivity)
  have h0 : (0 : Vec d) ∈ ball p R := by
    have := MRBridge.lp_smul p hp 0 (0 : Vec d)
    simp only [zero_smul, abs_zero, zero_mul] at this
    show lpNorm p 0 ≤ R
    rw [this]; exact hR.le
  have H : MRBridge.Hy p q G R ε f O S P ρ A k
      (C * (G * R) ^ (1 / ρ) * logFactor d (G * R / ε) ^ ((k : ℝ) / ρ)) :=
    { hG := hG
      hR := hR
      hε := hε
      hρ := hρ.1
      hρ1 := hρ.2
      hK0 := by
        have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ G * R) (1 / ρ)
        have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ logFactor d (G * R / ε)) ((k : ℝ) / ρ)
        positivity
      hO := hO
      hS := hS
      hP := hP
      hold := MRBridge.holder_dual q hq
      first := fun N Γ hΓ z zh h1 h2 => MRBridge.first_conj q hq d N G Γ hG hΓ z zh h1 h2
      hK := fun N Γ hN hεΓ hmv => hC d G R ε Γ N hG hR hε hεΓ hN hmv
      h0 := h0
      init := fun x hx => by
        have h1 := hf.2 x 0
        rw [sub_zero] at h1
        have h2 := MRBridge.lp_mono p q hp hpq x
        have h3 : lpNorm p x ≤ R := hx
        have h4 := (abs_le.mp h1).2
        have h5 : f 0 - f x ≤ G * R := by
          have := abs_le.mp h1
          nlinarith
        nlinarith }
  obtain ⟨n, ph, hdone, hcert, hpts, hne, hG1, hG2⟩ := MRBridge.ac_trace H
  refine ⟨n, hdone, hcert, ?_, hpts⟩
  have hlen : 1 ≤ (bundleRun G R ε O S P n).history.length := List.length_pos_iff.mpr hne
  have hb := hBud d G R ε ph ((bundleRun G R ε O S P n).history.length - 1) hG hR hε
    (by rw [Nat.cast_sub hlen]; push_cast; exact hG1) hG2
  rw [Nat.cast_sub hlen] at hb
  push_cast at hb
  linarith
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization
namespace MRBridge
variable {d : ℕ}
lemma hist_step (ε : ℝ) (O : Oracle d) (S : ModelSolver d) (Pv : CenterProvider d)
    (s : BundleState d) :
    (bundleStep ε O S Pv s).history = s.history ∨
      ∃ o, (bundleStep ε O S Pv s).history = s.history ++ [o] := by
  by_cases h1 : s.done = true
  · left; rw [MRBridge.step_done h1]
  have h1' : s.done = false := by simpa using h1
  by_cases h2 : s.phase = none ∧ s.upper - s.lower ≤ ε
  · left; rw [MRBridge.step_fin h1' h2]
  by_cases h3 : (activePhase s).lower + (activePhase s).gap / 8 ≤ (S s).a
  · left; rw [MRBridge.step_cert h1' h2 h3]
  · right; rw [MRBridge.step_query h1' h2 h3]; exact ⟨_, rfl⟩
lemma hist_ne (G R ε : ℝ) (O : Oracle d) (S : ModelSolver d) (Pv : CenterProvider d) :
    ∀ n, (bundleRun G R ε O S Pv n).history ≠ [] := by
  intro n
  induction n with
  | zero => show (bundleInit G R O).history ≠ []; simp [bundleInit]
  | succ n ih =>
    rw [MRBridge.run_succ]
    rcases hist_step ε O S Pv (bundleRun G R ε O S Pv n) with h | ⟨o, h⟩
    · rw [h]; exact ih
    · rw [h]; simp
lemma cq_step {ε : ℝ} {O : Oracle d} {S : ModelSolver d} {Pv : CenterProvider d}
    {s : BundleState d} (hcq : CenterQuery ε S s) :
    (bundleStep ε O S Pv s).history = s.history ++ [⟨Pv s, O s.history (Pv s)⟩] := by
  have h2 : ¬ (s.phase = none ∧ s.upper - s.lower ≤ ε) := by
    rintro ⟨hp, hg⟩
    rcases hcq.2.1 with h | h
    · exact h hp
    · linarith
  rw [MRBridge.step_query hcq.1 h2 (not_le.mpr hcq.2.2)]
lemma cut_affine (o : Observation d) (x y : Vec d) (a b : ℝ) (hab : a + b = 1) :
    cut o (a • x + b • y) = a * cut o x + b * cut o y := by
  unfold cut
  have e : a • x + b • y - o.point = a • (x - o.point) + b • (y - o.point) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have : o.answer.val = a * o.answer.val + b * o.answer.val := by
    rw [← add_mul, hab, one_mul]
  linarith
lemma cut_continuous (o : Observation d) : Continuous (fun x => cut o x) := by
  unfold cut dotProduct
  fun_prop
lemma lp_continuous (p : ℝ≥0∞) (hp : 1 ≤ p) : Continuous (fun x : Vec d => lpNorm p x) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  exact continuous_norm.comp (PiLp.continuous_toLp p _)
lemma body_of {p : ℝ≥0∞} (hp : 1 ≤ p) {R : ℝ} (h : History d) (hne : h ≠ []) (c : ℝ)
    (hnon : ∃ y ∈ ball p R, bundle h y ≤ c) :
    Body p R {x | x ∈ ball p R ∧ bundle h x ≤ c} := by
  obtain ⟨y0, hy0, hy0c⟩ := hnon
  have hR : 0 ≤ R := le_trans (MRBridge.lp_nonneg p y0) hy0
  have hset : {x | x ∈ ball p R ∧ bundle h x ≤ c} =
      {x : Vec d | lpNorm p x ≤ R} ∩ ⋂ o ∈ h, {x | cut o x ≤ c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun o ho => le_trans (MRBridge.cut_le_bundle ho x) h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, MRBridge.bundle_le hne (fun o ho => h2 o ho)⟩
  have hclosed : IsClosed {x | x ∈ ball p R ∧ bundle h x ≤ c} := by
    rw [hset]
    refine IsClosed.inter (isClosed_le (lp_continuous p hp) continuous_const) ?_
    exact isClosed_biInter fun o _ => isClosed_le (cut_continuous o) continuous_const
  refine ⟨⟨y0, hy0, hy0c⟩, ?_, ?_, fun x hx => hx.1⟩
  · apply Metric.isCompact_of_isClosed_isBounded hclosed
    apply (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact le_trans (NSI.abs_le_lpNorm p hp x i) hx.1
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · show lpNorm p (a • x + b • y) ≤ R
      have h1 := MRBridge.lp_add_le p hp (a • x) (b • y)
      rw [MRBridge.lp_smul p hp, MRBridge.lp_smul p hp, abs_of_nonneg ha,
        abs_of_nonneg hb] at h1
      have hx1 : lpNorm p x ≤ R := hx.1
      have hy1 : lpNorm p y ≤ R := hy.1
      have e1 := mul_le_mul_of_nonneg_left hx1 ha
      have e2 := mul_le_mul_of_nonneg_left hy1 hb
      have : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
      linarith
    · apply MRBridge.bundle_le hne
      intro o ho
      rw [cut_affine o x y a b hab]
      have h1 := le_trans (MRBridge.cut_le_bundle ho x) hx.2
      have h2 := le_trans (MRBridge.cut_le_bundle ho y) hy.2
      have e1 := mul_le_mul_of_nonneg_left h1 ha
      have e2 := mul_le_mul_of_nonneg_left h2 hb
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
lemma bundle_take_mono {h : History d} {m : ℕ} (hm : h.take m ≠ []) (x : Vec d) :
    bundle (h.take m) x ≤ bundle (h.take (m + 1)) x := by
  apply MRBridge.bundle_le hm
  intro o ho
  apply MRBridge.cut_le_bundle _ x
  exact (List.take_prefix_take_left (Nat.le_succ m)).subset ho
theorem approx_of_stable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {G R ε ρ A : ℝ} {k : ℕ}
    (hG : 0 < G) (hε : 0 < ε) {O : Oracle d} {C : List (Set (Vec d)) → Vec d}
    (hC : StableSelector p q R ρ A k C) {S : ModelSolver d} (hS : ValidModelSolver p R S) :
    ApproximateProvider p q G R ε ρ A k O S (fun b => C (phaseBodies p R b)) := by
  intro n
  dsimp only
  intro h0
  refine ⟨fun t => C (phaseBodies p R
    (bundleRun G R ε O S (fun b => C (phaseBodies p R b)) (n + t))), fun N hN => ?_⟩
  set Pv : CenterProvider d := fun b => C (phaseBodies p R b) with hPv
  set run := bundleRun G R ε O S Pv with hrun
  simp only [Nat.add_zero] at h0 hN ⊢
  have hact : ∀ t ≤ N, activePhase (run (n + t)) = activePhase (run n) := fun t ht => (hN t ht).2
  have hcq : ∀ t ≤ N, CenterQuery ε S (run (n + t)) := fun t ht => (hN t ht).1
  have hstart : (activePhase (run n)).start = (run n).history.length := by simp [activePhase, h0]
  have hgap : (activePhase (run n)).gap = (run n).upper - (run n).lower := by
    simp [activePhase, h0]
  have hgpos : 0 < (activePhase (run n)).gap := by
    have h := (hcq 0 (Nat.zero_le _)).2.1
    simp only [Nat.add_zero] at h
    rcases h with h | h
    · exact absurd h0 h
    · rw [hgap]; linarith
  have hstep : ∀ t, t < N → (run (n + (t + 1))).history =
      (run (n + t)).history ++ [⟨Pv (run (n + t)), O (run (n + t)).history (Pv (run (n + t)))⟩] := by
    intro t ht
    rw [show n + (t + 1) = (n + t) + 1 by omega, hrun, MRBridge.run_succ]
    exact cq_step (hcq t ht.le)
  have hlen : ∀ t ≤ N, (run (n + t)).history.length = (activePhase (run n)).start + t := by
    intro t
    induction t with
    | zero => intro _; simp [hstart]
    | succ t ih =>
      intro ht
      rw [hstep t (by omega), List.length_append, ih (by omega)]
      simp only [List.length_singleton]
      omega
  have hpref : ∀ t ≤ N, (run (n + t)).history <+: (run (n + N)).history := by
    intro t ht
    have key : ∀ m, t + m ≤ N → (run (n + t)).history <+: (run (n + (t + m))).history := by
      intro m
      induction m with
      | zero => intro _; exact List.prefix_refl _
      | succ m ih =>
        intro hm
        rw [show t + (m + 1) = (t + m) + 1 by omega, hstep (t + m) (by omega)]
        exact (ih (by omega)).trans (List.prefix_append _ _)
    have := key (N - t) (by omega)
    rwa [show t + (N - t) = N by omega] at this
  have htake : ∀ t ≤ N, (run (n + t)).history =
      (run (n + N)).history.take ((activePhase (run n)).start + t) := by
    intro t ht; rw [← hlen t ht]; exact List.prefix_iff_eq_take.mp (hpref t ht)
  have hst1 : 1 ≤ (activePhase (run n)).start := by
    rw [hstart]; exact List.length_pos_iff.mpr (hist_ne G R ε O S Pv n)
  set K : ℕ → Set (Vec d) := fun t => {x | x ∈ ball p R ∧
    bundle ((run (n + N)).history.take ((activePhase (run n)).start + t)) x ≤
      low (activePhase (run n))} with hK
  have hlev : ∀ t ≤ N, levelBody p R (run (n + t)) = K t := by
    intro t ht
    unfold levelBody
    rw [hact t ht, htake t ht]
  have hpb : ∀ t ≤ N, phaseBodies p R (run (n + t)) = requestPrefix K t := by
    intro t ht
    unfold phaseBodies requestPrefix
    dsimp only
    rw [hact t ht, hlen t ht,
      show (activePhase (run n)).start + t - (activePhase (run n)).start + 1 = t + 1 by omega]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [hK]
    dsimp only
    rw [htake t ht, List.take_take, min_eq_left (by omega)]
  have hne : ∀ t, (run (n + N)).history.take ((activePhase (run n)).start + t) ≠ [] := by
    intro t
    rw [Ne, List.take_eq_nil_iff]
    push Not
    exact ⟨by omega, hist_ne G R ε O S Pv (n + N)⟩
  have hnest : Nested p R N K := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · apply body_of hp _ (hne t)
      have hc := hS (run (n + t)) (hist_ne G R ε O S Pv (n + t)) (by rw [hact t ht]; exact hgpos)
      obtain ⟨hy, -, hyb, hab⟩ := hc
      have hq' := (hcq t ht).2.2
      rw [hact t ht] at hab hq'
      refine ⟨(S (run (n + t))).y, hy, ?_⟩
      rw [← htake t ht]
      unfold low
      linarith
    · intro x hx
      exact ⟨hx.1, le_trans (bundle_take_mono (hne t) x) hx.2⟩
  have h00 : lpNorm q (0 : Vec d) = 0 := by
    have := MRBridge.lp_smul q hq 0 (0 : Vec d)
    simpa using this
  refine ⟨fun t ht => ?_, fun hN1 => ?_⟩
  · have hmem := hC.1 N K hnest t ht
    rw [← hpb t ht, ← hlev t ht] at hmem
    refine ⟨hmem, hmem, ?_⟩
    rw [sub_self, h00]
    have := hgpos
    positivity
  · have hmv := hC.2 N hN1 K hnest
    refine le_trans (le_of_eq ?_) hmv
    unfold movement
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    simp only
    rw [hpb (t + 1) (by omega), hpb t (by omega)]
end MRBridge
theorem solution (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p ≤ q)
    (ρ A : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1) (hA : 0 < A) (k : ℕ) :
    ∃ B : ℝ, ∃ j : ℕ, 0 < B ∧
      ∀ d : ℕ, 0 < d → ∀ G R ε : ℝ, 0 < G → 0 < R → 0 < ε →
      ∀ f : Vec d → ℝ, Objective q G f → ∀ O : Oracle d, ValidOracle p q G R f O →
      ∀ C : List (Set (Vec d)) → Vec d, StableSelector p q R ρ A k C →
      ∀ S : ModelSolver d, ValidModelSolver p R S →
      ∃ n : ℕ,
        let s := bundleRun G R ε O S (fun b => C (phaseBodies p R b)) n
        s.done = true ∧ CertifiedOutput p R ε f s ∧
        (s.history.length : ℝ) ≤ oracleBudget B j ρ d G R ε ∧
        ∀ o ∈ s.history, o.point ∈ ball p R := by
  have hq : 1 ≤ q := le_trans hp hpq
  obtain ⟨B, j, hB, hmain⟩ := (MRBridge.approx_centers_main p q hp hpq ρ A hρ hA k).2
  refine ⟨B, j, hB, fun d hd G R ε hG hR hε f hf O hO C hC S hS => ?_⟩
  exact hmain d hd G R ε hG hR hε f hf O hO S hS _ (MRBridge.approx_of_stable hp hq hG hε hC hS)
