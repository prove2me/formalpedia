-- Prove2me | solution 1 for SphereSOS.Rate.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:05.253568+00:00
-- url     : https://prove2.me/submissions/e48e5534-2c65-4ac1-8751-c71eac31349b

import Mathlib
import Definitions.hex_20.hex_28.Def_SphereSOS_Rate_Rho

open SphereSOS
open SphereSOS.Rate

/-- Fang–Fawzi, arXiv:1908.05155v1, Theorem 10, p. 10.
The quadratic kernel error has a uniform positive lower bound of order `(d / ℓ)^2`
above an absolute linear threshold. Both constants precede dimension and level;
`rho d 1 ℓ` is the published extended-nonnegative-real version of `ρ₂(d, ℓ)`.
The sphere domain includes `d = 2`. -/
theorem solution :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ d ℓ : ℕ, 2 ≤ d → a * (d : ℝ) ≤ (ℓ : ℝ) →
        ENNReal.ofReal (C * ((d : ℝ) / (ℓ : ℝ)) ^ 2) ≤
          SphereSOS.Rate.rho d 1 ℓ := by
            have arith : ∀ (dd ll B E D F g : ℝ), 2 ≤ dd → dd ≤ ll → 0 ≤ F → F ≤ B → 0 ≤ D →
                D ≤ 2 * ll ^ 2 → E ^ 2 ≤ F * D → 4 * E = 2 * dd * (1 - B) - 2 →
                g * (dd - 1) = dd * (1 - B) - 1 → g ≤ 1 - (1 / 128) * (dd / ll) ^ 2 := by
              intro dd ll B E D F g h2 hl hF0 hFB hD0 hDl hCS hEq hg
              have hd1 : 0 < dd - 1 := by linarith
              have hB0 : 0 ≤ B := le_trans hF0 hFB
              have h' : (1 - g - B) * (dd - 1) = B := by linear_combination (-1) * hg
              have hgap : B ≤ 1 - g := by
                have := (mul_nonneg_iff_of_pos_right hd1).mp (h' ▸ hB0)
                linarith
              have hℓpos : 0 < ll := by linarith
              have hδl : (1 / 128) * (dd / ll) ^ 2 * ll ^ 2 = dd ^ 2 / 128 := by
                field_simp
              have hl2 : 0 < ll ^ 2 := by positivity
              have hdl2 : dd ^ 2 ≤ ll ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
              have hBδ : (1 / 128) * (dd / ll) ^ 2 ≤ B := by
                rcases le_or_gt (1/4) B with hb | hb
                · have h4 : (1 / 128) * (dd / ll) ^ 2 * ll ^ 2 ≤ B * ll ^ 2 := by
                    rw [hδl]
                    have := mul_le_mul_of_nonneg_right hb hl2.le
                    linarith
                  exact le_of_mul_le_mul_right h4 hl2
                · have hE1 : dd / 8 ≤ E := by
                    have := mul_le_mul_of_nonneg_left hb.le (show (0:ℝ) ≤ dd by linarith)
                    linarith
                  have hE2 : (dd / 8) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) hE1 2
                  have h3 : E ^ 2 ≤ B * (2 * ll ^ 2) := by
                    calc E ^ 2 ≤ F * D := hCS
                      _ ≤ B * D := mul_le_mul_of_nonneg_right hFB hD0
                      _ ≤ B * (2 * ll ^ 2) := mul_le_mul_of_nonneg_left hDl hB0
                  have h4 : (1 / 128) * (dd / ll) ^ 2 * ll ^ 2 ≤ B * ll ^ 2 := by
                    rw [hδl]
                    have : (dd / 8) ^ 2 = dd ^ 2 / 64 := by ring
                    linarith
                  exact le_of_mul_le_mul_right h4 hl2
              linarith
            have h1t : ∀ t : ℝ, t ∈ Set.Icc (-1:ℝ) 1 → 0 ≤ 1 - t ^ 2 := by
              intro t ht
              have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ⟨ht.1, ht.2⟩)
              linarith
            have pid1 : ∀ q : Polynomial ℝ, Polynomial.derivative (Polynomial.X ^ 2) * Polynomial.derivative (q * q) *
                (1 - Polynomial.X ^ 2) = Polynomial.C 4 * (q * Polynomial.derivative q * Polynomial.X *
                (1 - Polynomial.X ^ 2)) := by
              intro q
              rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul,
                show (Polynomial.C (4:ℝ)) = 4 from map_ofNat Polynomial.C 4]
              norm_num
              simp only [show (Polynomial.C (2:ℝ)) = 2 from map_ofNat Polynomial.C 2]; ring
            have pid2 : ∀ (q : Polynomial ℝ) (d : ℝ), (Polynomial.C (d - 1) * Polynomial.X *
                Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℝ) - (1 - Polynomial.X ^ 2) *
                Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℝ))) * (q * q) =
                Polynomial.C (2 * d) * (q * q * Polynomial.X ^ 2) - Polynomial.C 2 * (q * q) := by
              intro q d
              rw [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
              simp only [Polynomial.C_mul, Polynomial.C_sub,
                show (Polynomial.C (2:ℝ)) = 2 from map_ofNat Polynomial.C 2, Polynomial.C_1]
              norm_num
              simp only [show (Polynomial.C (2:ℝ)) = 2 from map_ofNat Polynomial.C 2]; ring
            have pid3 : ∀ (q : Polynomial ℝ) (s : ℝ),
                (q * Polynomial.X + Polynomial.C s * Polynomial.derivative q) ^ 2 * (1 - Polynomial.X ^ 2) =
                Polynomial.C (s * s) * (Polynomial.derivative q * Polynomial.derivative q * (1 - Polynomial.X ^ 2)) +
                Polynomial.C (2 * s) * (q * Polynomial.derivative q * Polynomial.X * (1 - Polynomial.X ^ 2)) +
                q * q * Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) := by
              intro q s
              rw [Polynomial.C_mul, Polynomial.C_mul, show Polynomial.C (2:ℝ) = 2 from map_ofNat Polynomial.C 2]
              ring
            have core : ∀ d ℓ : ℕ, 2 ≤ d → (d : ℝ) ≤ (ℓ : ℝ) → ∀ q : Polynomial ℝ,
                q.natDegree ≤ ℓ → SphereSOS.Rate.gegCoeff d (q ^ 2) 0 = 1 →
                SphereSOS.Rate.gegCoeff d (q ^ 2) 2 ≤ 1 - (1 / 128) * ((d : ℝ) / (ℓ : ℝ)) ^ 2 := by
              intro d ℓ hd hℓ q hq h0
              have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
              have hwnn : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ SphereSOS.Rate.wbar d t := by
                intro t ht
                unfold SphereSOS.Rate.wbar SphereSOS.Rate.w
                have h1 : 0 ≤ 1 - t ^ 2 := h1t t ht
                apply div_nonneg (Real.rpow_nonneg h1 _)
                apply intervalIntegral.integral_nonneg (by norm_num)
                intro s hs
                have : 0 ≤ 1 - s ^ 2 := h1t s hs
                exact Real.rpow_nonneg this _
              have hwint : IntervalIntegrable (SphereSOS.Rate.w d) MeasureTheory.volume (-1) 1 := by
                by_contra h
                have hz : ∫ s in (-1:ℝ)..1, SphereSOS.Rate.w d s = 0 := intervalIntegral.integral_undef h
                have : ∀ t, SphereSOS.Rate.wbar d t = 0 := fun t => by simp [SphereSOS.Rate.wbar, hz]
                simp [SphereSOS.Rate.gegCoeff, this] at h0
              have hwbint : IntervalIntegrable (SphereSOS.Rate.wbar d) MeasureTheory.volume (-1) 1 :=
                hwint.div_const _
              have hpint : ∀ P : Polynomial ℝ,
                  IntervalIntegrable (fun t => P.eval t * SphereSOS.Rate.wbar d t) MeasureTheory.volume (-1) 1 :=
                fun P => hwbint.continuousOn_mul P.continuous.continuousOn
              obtain ⟨I, hI⟩ : ∃ I : Polynomial ℝ →ₗ[ℝ] ℝ,
                  ∀ P, I P = ∫ t in (-1:ℝ)..1, P.eval t * SphereSOS.Rate.wbar d t :=
                ⟨{ toFun := fun P => ∫ t in (-1:ℝ)..1, P.eval t * SphereSOS.Rate.wbar d t,
                   map_add' := fun P Q => by
                     simp only [Polynomial.eval_add, add_mul]
                     exact intervalIntegral.integral_add (hpint P) (hpint Q)
                   map_smul' := fun c P => by
                     simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
                     exact intervalIntegral.integral_const_mul c _ }, fun P => rfl⟩
              have Ipos : ∀ P : Polynomial ℝ, (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ P.eval t) → 0 ≤ I P := by
                intro P hP; rw [hI]
                apply intervalIntegral.integral_nonneg (by norm_num)
                intro t ht; exact mul_nonneg (hP t ht) (hwnn t ht)
              -- the Gegenbauer differential operator
              set Lp : Polynomial ℝ → Polynomial ℝ := fun p =>
                Polynomial.C ((d:ℝ) - 1) * Polynomial.X * Polynomial.derivative p -
                  (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative p) with hLp
              have ibp : ∀ p r : Polynomial ℝ,
                  I (Polynomial.derivative p * Polynomial.derivative r * (1 - Polynomial.X ^ 2)) = I (Lp p * r) := by
                intro p r
                set Z := ∫ s in (-1:ℝ)..1, SphereSOS.Rate.w d s
                set e : ℝ := ((d:ℝ) - 3) / 2 + 1 with he
                have he0 : 0 < e := by rw [he]; linarith
                have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -1) (b := 1)
                  (f := fun t => (1 - t ^ 2) ^ e * ((Polynomial.derivative p).eval t * r.eval t) / Z)
                  (f' := fun t => -((Lp p * r - Polynomial.derivative p * Polynomial.derivative r *
                    (1 - Polynomial.X ^ 2)).eval t * SphereSOS.Rate.wbar d t))
                  (by norm_num) ?_ ?_ (hpint _).neg
                · rw [intervalIntegral.integral_neg] at key
                  have h1 : (1:ℝ) - 1 ^ 2 = 0 := by norm_num
                  have h2 : (1:ℝ) - (-1) ^ 2 = 0 := by norm_num
                  simp only [h1, h2, Real.zero_rpow he0.ne', zero_mul, zero_div, sub_zero, neg_eq_zero] at key
                  have := map_sub I (Lp p * r) (Polynomial.derivative p * Polynomial.derivative r * (1 - Polynomial.X ^ 2))
                  rw [hI (Lp p * r - _), key] at this
                  linarith
                · apply Continuous.continuousOn
                  apply Continuous.div_const
                  apply Continuous.mul
                  · exact Continuous.rpow_const (by continuity) (fun x => Or.inr he0.le)
                  · exact (Polynomial.continuous _).mul (Polynomial.continuous _)
                · intro t ht
                  have hpos : 0 < 1 - t ^ 2 := by
                    have : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr (abs_lt.mpr ⟨ht.1, ht.2⟩)
                    linarith
                  have hA : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t :=
                    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by norm_num)
                  have hB := (hA.rpow_const (p := e) (Or.inl hpos.ne')).mul
                    (((Polynomial.derivative p).hasDerivAt t).mul (r.hasDerivAt t))
                  have hC := hB.div_const Z
                  refine hC.congr_deriv ?_
                  simp only [SphereSOS.Rate.wbar, hLp, Polynomial.eval_sub, Polynomial.eval_mul,
                    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Pi.mul_apply]
                  rw [show ∫ s in (-1:ℝ)..1, SphereSOS.Rate.w d s = Z from rfl]
                  simp only [SphereSOS.Rate.w]
                  have : e - 1 = ((d:ℝ) - 3) / 2 := by rw [he]; ring
                  rw [this, he, Real.rpow_add_one hpos.ne']
                  ring
              have hLc : ∀ u : Polynomial ℝ, ∀ m : ℕ, (Lp u).coeff m =
                  ((m:ℝ) * ((m:ℝ) + d - 2)) * u.coeff m - ((m:ℝ)+1)*((m:ℝ)+2) * u.coeff (m+2) := by
                intro u m
                have e1 : Lp u = Polynomial.C ((d:ℝ) - 1) * (Polynomial.X * Polynomial.derivative u) -
                    Polynomial.derivative (Polynomial.derivative u) +
                    Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative u) := by
                  simp only [hLp]; ring
                rw [e1, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow_mul']
                rcases m with _ | _ | m
                · simp [Polynomial.coeff_derivative]; ring
                · simp [Polynomial.coeff_derivative, Polynomial.coeff_X_mul]; ring
                · rw [Polynomial.coeff_X_mul]; simp [Polynomial.coeff_derivative]; push_cast; ring
              set lam : ℕ → ℝ := fun m => (m:ℝ) * ((m:ℝ) + d - 2) with hlam
              have lamlt : ∀ k n : ℕ, k < n → lam k < lam n := by
                intro k n hkn
                have : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
                have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
                have hm := mul_pos (show (0:ℝ) < (n:ℝ) - k by linarith) (show (0:ℝ) < (n:ℝ) + k + d - 2 by linarith)
                simp only [hlam]; linarith
              have lamle : ∀ k n : ℕ, k ≤ n → lam k ≤ lam n := by
                intro k n hkn
                rcases hkn.lt_or_eq with h | h
                · exact (lamlt k n h).le
                · rw [h]
              have hLadd : ∀ x y : Polynomial ℝ, Lp (x + y) = Lp x + Lp y := by
                intro x y; simp only [hLp, Polynomial.derivative_add]; ring
              have hLsub : ∀ x y : Polynomial ℝ, Lp (x - y) = Lp x - Lp y := by
                intro x y; simp only [hLp, Polynomial.derivative_sub]; ring
              have surj : ∀ n : ℕ, ∀ k : ℕ, k < n → ∀ s : Polynomial ℝ, s.natDegree ≤ k →
                  ∃ u : Polynomial ℝ, u.natDegree ≤ k ∧ Polynomial.C (lam n) * u - Lp u = s := by
                intro n k
                induction k with
                | zero =>
                  intro hk s hs
                  have hl : lam n ≠ 0 := by
                    have := lamlt 0 n hk; simp only [hlam] at this ⊢; simp at this; linarith
                  refine ⟨Polynomial.C (s.coeff 0 / lam n), by simp, ?_⟩
                  conv_rhs => rw [Polynomial.eq_C_of_natDegree_le_zero hs]
                  simp only [hLp, Polynomial.derivative_C, Polynomial.derivative_zero, mul_zero, sub_zero,
                    zero_sub, neg_zero, ← Polynomial.C_mul]
                  congr 1; field_simp
                | succ k ih =>
                  intro hk s hs
                  have hμ : lam n - lam (k+1) ≠ 0 := (sub_pos.mpr (lamlt (k+1) n hk)).ne'
                  set u0 := Polynomial.C (s.coeff (k+1) / (lam n - lam (k+1))) * Polynomial.X ^ (k+1) with hu0
                  obtain ⟨u1, hu1, hu1e⟩ := ih (by omega) (s - (Polynomial.C (lam n) * u0 - Lp u0)) (by
                    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
                    intro N hN
                    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hs
                    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hLc, hu0, Polynomial.coeff_X_pow]
                    rcases (show N = k+1 ∨ k+1 < N by omega) with h | h
                    · subst h
                      simp only [if_pos rfl, show k + 1 + 2 ≠ k + 1 by omega, if_false]
                      simp only [hlam] at hμ ⊢
                      field_simp
                      push_cast
                      ring
                    · rw [hs N h]; simp [show N ≠ k+1 by omega, show N+2 ≠ k+1 by omega])
                  refine ⟨u0 + u1, ?_, ?_⟩
                  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hu1 ⊢
                    intro N hN
                    simp only [Polynomial.coeff_add, hu0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hu1 N (by omega)]
                    simp [show N ≠ k+1 by omega]
                  · rw [hLadd]
                    linear_combination hu1e
              have hIC : ∀ (c : ℝ) (P : Polynomial ℝ), I (Polynomial.C c * P) = c * I P := by
                intro c P; rw [Polynomial.C_mul', map_smul, smul_eq_mul]
              have hsq : ∀ u : Polynomial ℝ, 0 ≤ I (u * u) := by
                intro u; apply Ipos; intro t _; rw [Polynomial.eval_mul]; exact mul_self_nonneg _
              have spec : ∀ n : ℕ, ∀ u : Polynomial ℝ, u.natDegree ≤ n →
                  I (Polynomial.derivative u * Polynomial.derivative u * (1 - Polynomial.X ^ 2)) ≤
                    lam n * I (u * u) := by
                intro n
                induction n with
                | zero =>
                  intro u hu
                  rw [Polynomial.derivative_of_natDegree_zero (by omega)]
                  simp [hlam]
                | succ n ih =>
                  intro q hq
                  have hIM : ∀ x y : Polynomial ℝ, I ((Polynomial.C (lam (n+1)) * x - Lp x) * y) =
                      lam (n+1) * I (x * y) - I (Lp x * y) := by
                    intro x y; rw [sub_mul, map_sub, mul_assoc, hIC]
                  have hMq : (Polynomial.C (lam (n+1)) * q - Lp q).natDegree ≤ n := by
                    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hq ⊢
                    intro N hN
                    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hLc]
                    rcases (show N = n+1 ∨ n+1 < N by omega) with h | h
                    · subst h; rw [hq (n+1+2) (by omega)]; simp only [hlam]; push_cast; ring
                    · rw [hq N h, hq (N+2) (by omega)]; ring
                  obtain ⟨u, hu, hue⟩ := surj (n+1) n (by omega) _ hMq
                  have hMv : Polynomial.C (lam (n+1)) * (q - u) - Lp (q - u) = 0 := by
                    rw [hLsub]; linear_combination -hue
                  have e2 : I ((Polynomial.C (lam (n+1)) * u - Lp u) * q) =
                      I ((Polynomial.C (lam (n+1)) * u - Lp u) * u) +
                      I ((Polynomial.C (lam (n+1)) * u - Lp u) * (q - u)) := by
                    rw [← map_add, ← mul_add]; congr 2; ring
                  have e3 : I ((Polynomial.C (lam (n+1)) * (q - u) - Lp (q - u)) * u) = 0 := by
                    rw [hMv, zero_mul, map_zero]
                  have h1 := hIM q q
                  have h2 := hIM u u
                  have h3 := hIM u (q - u)
                  have h4 := hIM (q - u) u
                  rw [hue] at e2 h2 h3
                  rw [← ibp] at h1 h2 h3 h4
                  have h5 : I (Polynomial.derivative u * Polynomial.derivative (q - u) * (1 - Polynomial.X ^ 2)) =
                      I (Polynomial.derivative (q - u) * Polynomial.derivative u * (1 - Polynomial.X ^ 2)) := by
                    congr 1; ring
                  have h6 : I (u * (q - u)) = I ((q - u) * u) := by rw [mul_comm]
                  have h7 := ih u hu
                  have h8 := hsq u
                  have h9 := lamle n (n+1) (by omega)
                  rw [h5, h6] at h3
                  linarith [mul_nonneg (sub_nonneg.mpr h9) h8]
              -- final assembly
              have hA1 : I (q * q) = 1 := by
                rw [← h0, hI]; simp only [SphereSOS.Rate.gegCoeff, SphereSOS.Rate.geg, Polynomial.eval_mul,
                  Polynomial.eval_pow, Polynomial.eval_one, mul_one, sq]
              have hg2 : SphereSOS.Rate.geg d 2 =
                  Polynomial.C (1 / ((d:ℝ) - 1)) * (Polynomial.C (d:ℝ) * Polynomial.X ^ 2 - 1) := by
                simp [SphereSOS.Rate.geg]; ring_nf; simp
              have hlam2 : SphereSOS.Rate.gegCoeff d (q ^ 2) 2 =
                  (1 / ((d:ℝ) - 1)) * ((d:ℝ) * I (q * q * Polynomial.X ^ 2) - I (q * q)) := by
                have : SphereSOS.Rate.gegCoeff d (q ^ 2) 2 = I (q ^ 2 * SphereSOS.Rate.geg d 2) := by
                  rw [hI]; simp only [SphereSOS.Rate.gegCoeff, Polynomial.eval_mul]
                rw [this, hg2]
                rw [show q ^ 2 * (Polynomial.C (1 / ((d:ℝ) - 1)) * (Polynomial.C (d:ℝ) * Polynomial.X ^ 2 - 1)) =
                  Polynomial.C (1 / ((d:ℝ) - 1)) * (Polynomial.C (d:ℝ) * (q * q * Polynomial.X ^ 2) - q * q) by ring]
                rw [hIC, map_sub, hIC]
              set B := I (q * q * (1 - Polynomial.X ^ 2)) with hB
              set X2 := I (q * q * Polynomial.X ^ 2) with hX2
              set E := I (q * Polynomial.derivative q * Polynomial.X * (1 - Polynomial.X ^ 2)) with hE
              set D := I (Polynomial.derivative q * Polynomial.derivative q * (1 - Polynomial.X ^ 2)) with hD
              set F := I (q * q * Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2)) with hF
              have hBX : B = 1 - X2 := by
                rw [hB, hX2, ← hA1, ← map_sub]; congr 1; ring
              have hEq : 4 * E = 2 * (d:ℝ) * X2 - 2 := by
                have := ibp (Polynomial.X ^ 2) (q * q)
                rw [pid1 q] at this
                rw [show Lp (Polynomial.X ^ 2) * (q * q) = Polynomial.C (2 * (d:ℝ)) * (q * q * Polynomial.X ^ 2) -
                    Polynomial.C 2 * (q * q) from pid2 q d] at this
                rw [hIC, map_sub, hIC, hIC, hA1] at this
                rw [hE, hX2]
                linear_combination this
              have hCS : E ^ 2 ≤ F * D := by
                have hq2 : ∀ s : ℝ, 0 ≤ D * (s * s) + 2 * E * s + F := by
                  intro s
                  have h := Ipos ((q * Polynomial.X + Polynomial.C s * Polynomial.derivative q) ^ 2 *
                    (1 - Polynomial.X ^ 2)) (by
                      intro t ht
                      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
                        Polynomial.eval_X]
                      have : 0 ≤ 1 - t ^ 2 := h1t t ht
                      positivity)
                  rw [pid3 q s] at h
                  rw [map_add, map_add, hIC, hIC] at h
                  rw [hD, hE, hF]; linarith only [h]
                have := discrim_le_zero hq2
                unfold discrim at this
                linarith only [this]
              have hFB : F ≤ B := by
                have h := Ipos (q * q * (1 - Polynomial.X ^ 2) ^ 2) (by
                  intro t ht
                  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
                    Polynomial.eval_X]
                  exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
                rw [show q * q * (1 - Polynomial.X ^ 2) ^ 2 = q * q * (1 - Polynomial.X ^ 2) -
                  q * q * Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) by ring, map_sub] at h
                rw [hB, hF]; linarith only [h]
              have hF0 : 0 ≤ F := by
                apply Ipos; intro t ht
                simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
                  Polynomial.eval_X]
                have : 0 ≤ 1 - t ^ 2 := h1t t ht
                have := mul_self_nonneg (Polynomial.eval t q)
                positivity
              have hD0 : 0 ≤ D := by
                apply Ipos; intro t ht
                simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
                  Polynomial.eval_X]
                have : 0 ≤ 1 - t ^ 2 := h1t t ht
                have := mul_self_nonneg (Polynomial.eval t (Polynomial.derivative q))
                positivity
              have hDl : D ≤ 2 * (ℓ:ℝ) ^ 2 := by
                have := spec ℓ q hq
                rw [hA1, mul_one] at this
                simp only [hlam] at this
                have := mul_le_mul_of_nonneg_left (show (ℓ:ℝ) + d - 2 ≤ 2 * ℓ by linarith) (Nat.cast_nonneg ℓ)
                linarith
              have hB0 : 0 ≤ B := le_trans hF0 hFB
              have hlamv : SphereSOS.Rate.gegCoeff d (q ^ 2) 2 * ((d:ℝ) - 1) = (d:ℝ) * (1 - B) - 1 := by
                have hd1 : (d:ℝ) - 1 ≠ 0 := by linarith
                rw [hlam2, hA1, hBX, mul_comm, ← mul_assoc, mul_one_div_cancel hd1, one_mul]; ring
              clear_value B X2 E D F
              have hX2' : X2 = 1 - B := by linarith only [hBX]
              rw [hX2'] at hEq
              exact arith d ℓ B E D F _ hdR hℓ hF0 hFB hD0 hDl hCS hEq hlamv
            refine ⟨1 / 128, 1, by norm_num, by norm_num, ?_⟩
            intro d ℓ hd hℓ
            rw [one_mul] at hℓ
            have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
            have hℓpos : (0 : ℝ) < ℓ := by linarith
            have hratio : ((d : ℝ) / (ℓ : ℝ)) ^ 2 ≤ 1 := by
              have : (d : ℝ) / ℓ ≤ 1 := by rw [div_le_one hℓpos]; linarith
              have h0 : 0 ≤ (d : ℝ) / ℓ := by positivity
              exact pow_le_one₀ h0 this
            unfold SphereSOS.Rate.rho
            refine le_iInf fun q => le_iInf fun hq => le_iInf fun h0 => ?_
            have hc := core d ℓ hd hℓ q hq h0
            simp only [Finset.Icc_self, Finset.sum_singleton, mul_one]
            set lam := SphereSOS.Rate.gegCoeff d (q ^ 2) 2
            set δ := (1 / 128 : ℝ) * ((d : ℝ) / (ℓ : ℝ)) ^ 2
            have hδ0 : 0 ≤ δ := by positivity
            have hδ1 : δ ≤ 1 := by simp only [δ]; linarith
            unfold SphereSOS.Rate.invDist
            split_ifs with hl
            · exact le_top
            · apply ENNReal.ofReal_le_ofReal
              rcases lt_or_gt_of_ne hl with hneg | hpos
              · have : lam⁻¹ < 0 := inv_lt_zero.mpr hneg
                rw [abs_of_neg (by linarith)]
                linarith
              · have hinv : 1 - lam ≤ lam⁻¹ - 1 := by
                  have h1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hl
                  have h2 : 0 ≤ (lam - 1) ^ 2 * lam⁻¹ := mul_nonneg (sq_nonneg _) (inv_pos.mpr hpos).le
                  have h3 : (lam - 1) ^ 2 * lam⁻¹ = lam * lam⁻¹ * lam - 2 * (lam * lam⁻¹) + lam⁻¹ := by ring
                  rw [h3, h1] at h2
                  linarith
                rw [abs_of_nonneg (by linarith)]
                linarith
