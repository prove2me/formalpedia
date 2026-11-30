-- Prove2me | solution 1 for EllipsoidGLS.Rounded.vol_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:13:47.367257+00:00
-- url     : https://prove2.me/submissions/147a94b3-f8db-4920-84a6-a0ee3208f486

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run
import Theorems.hex_27.hex_cc.Thm_EllipsoidGLS_Rounded_lemma_2_1
import Theorems.hex_ad.hex_61.Thm_EllipsoidGLS_Rounded_mem_ellipsoid_iff_forall
import Theorems.hex_27.hex_14.Thm_EllipsoidGLS_Rounded_volume_ellipsoid_congr

open Matrix EllipsoidGLS.Rounded

lemma vs_log_artanh (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 * u ^ 3 / 3 ≤ Real.log (1 + u) - Real.log (1 - u) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
  simp [Finset.sum_range_succ] at this
  norm_num at this
  linarith

lemma vs_real_ineq (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 2 / (3 * (n : ℝ) ^ 4)) :
    ((1 + θ) * ((2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2))) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1))
      ≤ Real.exp (-1 / (2 * (n : ℝ))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / n with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hnpos]; linarith
  have hlog := vs_log_artanh u hu0 hu1
  -- (n-1)/(n+1) = (1-u)/(1+u)
  have hfrac : ((n : ℝ) - 1) / ((n : ℝ) + 1) = Real.exp (-(Real.log (1 + u) - Real.log (1 - u))) := by
    have h1 : 0 < 1 + u := by linarith
    have h2 : 0 < 1 - u := by linarith
    rw [Real.exp_neg, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
    rw [hu]; field_simp
  have hs : (2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2) = 1 + 3 / (2 * (n : ℝ) ^ 2) := by
    field_simp
  have hbase : (1 + θ) * (1 + 3 / (2 * (n : ℝ) ^ 2)) ≤ Real.exp (θ + 3 / (2 * (n : ℝ) ^ 2)) := by
    rw [Real.exp_add]
    have e1 : 1 + θ ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
    have e2 : 1 + 3 / (2 * (n : ℝ) ^ 2) ≤ Real.exp (3 / (2 * (n : ℝ) ^ 2)) := by
      linarith [Real.add_one_le_exp (3 / (2 * (n : ℝ) ^ 2))]
    exact mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le
  rw [hs, hfrac]
  calc ((1 + θ) * (1 + 3 / (2 * (n : ℝ) ^ 2))) ^ n * Real.exp (-(Real.log (1 + u) - Real.log (1 - u)))
      ≤ Real.exp (θ + 3 / (2 * (n : ℝ) ^ 2)) ^ n *
          Real.exp (-(Real.log (1 + u) - Real.log (1 - u))) := by
        gcongr
    _ = Real.exp (n * (θ + 3 / (2 * (n : ℝ) ^ 2)) - (Real.log (1 + u) - Real.log (1 - u))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-1 / (2 * (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hnθ : n * θ ≤ 2 / (3 * (n : ℝ) ^ 3) := by
          calc (n : ℝ) * θ ≤ n * (2 / (3 * (n : ℝ) ^ 4)) := by gcongr
            _ = 2 / (3 * (n : ℝ) ^ 3) := by field_simp
        have : (n : ℝ) * (θ + 3 / (2 * (n : ℝ) ^ 2)) = n * θ + 3 / (2 * n) := by field_simp
        rw [this]
        have e3 : 2 * u + 2 * u ^ 3 / 3 = 2 / n + 2 / (3 * (n : ℝ) ^ 3) := by rw [hu]; field_simp
        have e4 : -1 / (2 * (n : ℝ)) = 3 / (2 * n) - 2 / n := by field_simp; ring
        linarith

lemma vs_symm_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (v w : Fin n → ℝ) :
    w ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ w := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA]

/-- Cauchy–Schwarz for a symmetric positive semidefinite quadratic form. -/
lemma vs_psd_cs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (hpos : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ A *ᵥ w) (v w : Fin n → ℝ) :
    (v ⬝ᵥ A *ᵥ w) ^ 2 ≤ (v ⬝ᵥ A *ᵥ v) * (w ⬝ᵥ A *ᵥ w) := by
  have h : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ A *ᵥ w) * (t * t) + (2 * (v ⬝ᵥ A *ᵥ w)) * t + (v ⬝ᵥ A *ᵥ v) := by
    intro t
    have := hpos (v + t • w)
    have hs := vs_symm_dot A hA v w
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at this
    rw [hs] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-- Entrywise perturbation of a quadratic form. -/
lemma vs_quad_pert {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (h : ∀ i j, |B i j - C i j| ≤ η) (v : Fin n → ℝ) :
    v ⬝ᵥ B *ᵥ v ≤ v ⬝ᵥ C *ᵥ v + n * η * (v ⬝ᵥ v) := by
  have hη : 0 ≤ η ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · right; exact h0
    · left; exact le_trans (abs_nonneg _) (h ⟨0, hpos⟩ ⟨0, hpos⟩)
  have key : v ⬝ᵥ (B - C) *ᵥ v ≤ η * (∑ i, |v i|) ^ 2 := by
    simp only [dotProduct, mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have := h i j
    simp only [Matrix.sub_apply]
    calc v i * ((B i j - C i j) * v j) ≤ |v i * ((B i j - C i j) * v j)| := le_abs_self _
      _ = |v i| * (|B i j - C i j| * |v j|) := by rw [abs_mul, abs_mul]
      _ ≤ |v i| * (η * |v j|) := by gcongr
      _ = η * (|v i| * |v j|) := by ring
      _ ≤ η * (|v j| * |v i|) := by rw [mul_comm (|v i|)]
  have hcs : (∑ i, |v i|) ^ 2 ≤ n * (v ⬝ᵥ v) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
    simpa [dotProduct, sq_abs, ← sq] using this
  have hsplit : v ⬝ᵥ B *ᵥ v = v ⬝ᵥ C *ᵥ v + v ⬝ᵥ (B - C) *ᵥ v := by
    rw [sub_mulVec, dotProduct_sub]; ring
  rcases hη with hη | h0
  · rw [hsplit]
    have : η * (∑ i, |v i|) ^ 2 ≤ η * (n * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hη
    nlinarith
  · subst h0
    simp [dotProduct, mulVec]

/-- Quadratic form of `A*`. -/
lemma vs_astar_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a v : Fin n → ℝ) :
    v ⬝ᵥ (Astar A a) *ᵥ v = ((2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2)) *
      (v ⬝ᵥ A *ᵥ v - (2 / ((n : ℝ) + 1)) * (bvec A a ⬝ᵥ v) ^ 2) := by
  unfold Astar
  rw [smul_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul, op_smul_eq_smul]
  rw [dotProduct_comm v (bvec A a)]
  ring

lemma vs_bvec_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a v : Fin n → ℝ)
    (hq : 0 < a ⬝ᵥ A *ᵥ a) :
    (bvec A a ⬝ᵥ v) ^ 2 = (v ⬝ᵥ A *ᵥ a) ^ 2 / (a ⬝ᵥ A *ᵥ a) := by
  unfold bvec
  rw [smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le, dotProduct_comm (A *ᵥ a) v]
  ring

/-- The congruence matrix: `W = c (I − t a uᵀ)`; quadratic form of `Wᵀ A W`. -/
lemma vs_cong_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (a : Fin n → ℝ)
    (c t : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((c • (1 - t • vecMulVec a (A *ᵥ a)))ᵀ * A * (c • (1 - t • vecMulVec a (A *ᵥ a)))ᵀᵀ) *ᵥ v
      = c ^ 2 * (v ⬝ᵥ A *ᵥ v - (2 * t - t ^ 2 * (a ⬝ᵥ A *ᵥ a)) * (v ⬝ᵥ A *ᵥ a) ^ 2) := by
  set W := c • (1 - t • vecMulVec a (A *ᵥ a))
  rw [transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hW : W *ᵥ v = c • (v - (t * (A *ᵥ a ⬝ᵥ v)) • a) := by
    simp only [W, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [hW]
  have h1 := vs_symm_dot A hA v a
  have h2 : A *ᵥ a ⬝ᵥ v = v ⬝ᵥ A *ᵥ a := dotProduct_comm _ _
  simp only [mulVec_smul, mulVec_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_eq_mul, h2]
  rw [h1]
  ring

lemma vs_cong_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (c t : ℝ) :
    ((c • (1 - t • vecMulVec a (A *ᵥ a)))ᵀ).det = c ^ n * (1 - t * (a ⬝ᵥ A *ᵥ a)) := by
  rw [det_transpose, det_smul, Fintype.card_fin]
  have : (1 : Matrix (Fin n) (Fin n) ℝ) - t • vecMulVec a (A *ᵥ a) =
      1 + replicateCol Unit (-t • a) * replicateRow Unit (A *ᵥ a) := by
    ext i j
    simp [vecMulVec, replicateCol, replicateRow, mul_apply, sub_eq_add_neg]
    ring
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
    dotProduct_comm]
  ring

lemma vs_one_le_dot {n : ℕ} (v : Fin n → ℝ) (h : 1 ≤ euclNorm v) : 1 ≤ v ⬝ᵥ v := by
  unfold euclNorm at h
  have h0 : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (v ⬝ᵥ v)]

lemma vs_N_ge {n : ℕ} (r R ε : ℝ) (c : Fin n → ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r) : 4 * n ^ 2 ≤ itN n R r ε c := by
  unfold itN
  have hX : 1 < 2 * R ^ 2 * euclNorm c / (r * ε) := by
    rw [one_lt_div (by positivity)]
    have h1 : r * ε < r * r := by nlinarith
    have h2 : r * r ≤ R ^ 2 := by nlinarith
    have h3 : R ^ 2 ≤ 2 * R ^ 2 * euclNorm c := by nlinarith [sq_nonneg R]
    linarith
  have hpos : 0 < ⌈Real.log (2 * R ^ 2 * euclNorm c / (r * ε))⌉₊ :=
    Nat.ceil_pos.mpr (Real.log_pos hX)
  calc 4 * n ^ 2 = 4 * n ^ 2 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hpos

lemma vs_nat_bound (n N k : ℕ) (hn : 2 ≤ n) (hN : 4 * n ^ 2 ≤ N) (hk : k ≤ N) :
    9 * n ^ 5 * 4 ^ k ≤ 2 * 2 ^ (5 * N) := by
  have h1 : n ^ 5 < 2 ^ (5 * n) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by norm_num)
  have h2 : 5 * n + 4 ≤ 3 * N + 1 := by nlinarith
  have h3 : 9 * n ^ 5 ≤ 2 ^ (3 * N + 1) := by
    calc 9 * n ^ 5 ≤ 2 ^ 4 * 2 ^ (5 * n) := by omega
      _ = 2 ^ (5 * n + 4) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (3 * N + 1) := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 4 ^ k ≤ 2 ^ (2 * N) := by
    calc 4 ^ k ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hk
      _ = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
  calc 9 * n ^ 5 * 4 ^ k ≤ 2 ^ (3 * N + 1) * 2 ^ (2 * N) := Nat.mul_le_mul h3 h4
    _ = 2 * 2 ^ (5 * N) := by rw [← pow_add]; ring_nf

lemma vs_theta_bound (n N k : ℕ) (hn : 2 ≤ n) (hN : 4 * n ^ 2 ≤ N) (hk : k ≤ N) (R : ℝ)
    (hR : 1 ≤ R) :
    3 * (n : ℝ) * (2 : ℝ) ^ (-((5 * N : ℕ) : ℤ)) / (R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)))
      ≤ 2 / (3 * (n : ℝ) ^ 4) := by
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  have hreal : (9 : ℝ) * (n : ℝ) ^ 5 * 4 ^ k ≤ 2 * 2 ^ (5 * N) := by
    exact_mod_cast vs_nat_bound n N k hn hN hk
  have hn0 : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 2 ^ (5 * N) := by positivity
  have : 3 * (n : ℝ) * ((2 : ℝ) ^ (5 * N))⁻¹ / (R ^ 2 * ((4 : ℝ) ^ k)⁻¹) =
      3 * n * 4 ^ k / (R ^ 2 * 2 ^ (5 * N)) := by
    field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (2 : ℝ) * 2 ^ (5 * N) ≤ 2 * (R ^ 2 * 2 ^ (5 * N)) := by nlinarith
  nlinarith

theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    ∀ k < N,
      MeasureTheory.volume (LinearOptimization.ellipsoid (x (k + 1)) (A (k + 1))) ≤
        ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := by
  intro k hk
  have L := lemma_2_1 hn K a₀ c r R ε hK hc hε hεr hR N hN x A feas a d hrun
  obtain ⟨hPD, -, -, hlow⟩ := L k hk.le
  obtain ⟨hPD1, -, -, -⟩ := L (k + 1) hk
  obtain ⟨horacle, -, hAr, -⟩ := hrun.2.2 k hk
  have hN4 : 4 * n ^ 2 ≤ N := by
    rw [hN]; exact vs_N_ge r R ε c hK.2.2.1 hK.2.2.2.1 hc hε hεr
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha1 : 1 ≤ a k ⬝ᵥ a k := by
    rcases horacle with ⟨-, -, hak⟩ | ⟨-, hd, -, hak⟩
    · rw [hak]; exact vs_one_le_dot c hc
    · rw [hak]; simpa [neg_dotProduct, dotProduct_neg] using vs_one_le_dot (d k) hd
  have hm : 0 < R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hpsd : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ A k *ᵥ w := by
    intro w
    have h0 : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    nlinarith [hlow w]
  have hq : R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) ≤ a k ⬝ᵥ A k *ᵥ a k := by nlinarith [hlow (a k)]
  have hqpos : 0 < a k ⬝ᵥ A k *ᵥ a k := lt_of_lt_of_le hm hq
  have hAT : (A k)ᵀ = A k := by
    have h := hPD.1
    rw [isHermitian_iff_isSymm] at h
    exact h
  -- lower bound for A*
  have hs1 : 1 ≤ (2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hγ : 2 / ((n : ℝ) + 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hγ0 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hstar_low : ∀ v : Fin n → ℝ,
      R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) / 3 * (v ⬝ᵥ v) ≤ v ⬝ᵥ Astar (A k) (a k) *ᵥ v := by
    intro v
    rw [vs_astar_form, vs_bvec_dot _ _ _ hqpos]
    have hcs := vs_psd_cs (A k) hAT hpsd v (a k)
    have hvv := hlow v
    have hvA := hpsd v
    have h1 : (v ⬝ᵥ A k *ᵥ a k) ^ 2 / (a k ⬝ᵥ A k *ᵥ a k) ≤ v ⬝ᵥ A k *ᵥ v := by
      rw [div_le_iff₀ hqpos]; linarith
    have h0 : 0 ≤ (v ⬝ᵥ A k *ᵥ a k) ^ 2 / (a k ⬝ᵥ A k *ᵥ a k) := by positivity
    have hZ : (v ⬝ᵥ A k *ᵥ v) / 3 ≤ v ⬝ᵥ A k *ᵥ v -
        2 / ((n : ℝ) + 1) * ((v ⬝ᵥ A k *ᵥ a k) ^ 2 / (a k ⬝ᵥ A k *ᵥ a k)) := by
      nlinarith
    have hZ0 : 0 ≤ v ⬝ᵥ A k *ᵥ v -
        2 / ((n : ℝ) + 1) * ((v ⬝ᵥ A k *ᵥ a k) ^ 2 / (a k ⬝ᵥ A k *ᵥ a k)) := by linarith
    nlinarith
  -- rounding
  set η : ℝ := (2 : ℝ) ^ (-((itP N : ℕ) : ℤ)) with hη
  set θ : ℝ := 3 * (n : ℝ) * η / (R ^ 2 * (4 : ℝ) ^ (-(k : ℤ))) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθb : θ ≤ 2 / (3 * (n : ℝ) ^ 4) := by
    rw [hθ, hη]; unfold itP; exact vs_theta_bound n N k hn hN4 hk.le R hR
  have hround : ∀ v : Fin n → ℝ,
      v ⬝ᵥ A (k + 1) *ᵥ v ≤ (1 + θ) * (v ⬝ᵥ Astar (A k) (a k) *ᵥ v) := by
    intro v
    have h1 := vs_quad_pert (A (k + 1)) (Astar (A k) (a k)) η hAr v
    have h2 := hstar_low v
    have h3 : θ * (R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) / 3 * (v ⬝ᵥ v)) = n * η * (v ⬝ᵥ v) := by
      rw [hθ]; field_simp
    have h4 : θ * (R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) / 3 * (v ⬝ᵥ v)) ≤
        θ * (v ⬝ᵥ Astar (A k) (a k) *ᵥ v) := mul_le_mul_of_nonneg_left h2 hθ0
    nlinarith
  -- congruence matrix
  set s : ℝ := (2 * (n : ℝ) ^ 2 + 3) / (2 * (n : ℝ) ^ 2) with hs
  set q : ℝ := a k ⬝ᵥ A k *ᵥ a k with hqdef
  set c0 : ℝ := Real.sqrt ((1 + θ) * s) with hc0
  set β : ℝ := 1 - Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) + 1)) with hβ
  set t : ℝ := β / q with ht
  set W : Matrix (Fin n) (Fin n) ℝ := c0 • (1 - t • vecMulVec (a k) (A k *ᵥ a k)) with hW
  have hfrac0 : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  have h1β : (1 - β) ^ 2 = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    rw [hβ, sub_sub_cancel, Real.sq_sqrt hfrac0.le]
  have h1βpos : 0 < 1 - β := by rw [hβ, sub_sub_cancel]; exact Real.sqrt_pos.mpr hfrac0
  have hc0sq : c0 ^ 2 = (1 + θ) * s := by
    rw [hc0, Real.sq_sqrt]; positivity
  have hc0pos : 0 < c0 := by rw [hc0]; apply Real.sqrt_pos.mpr; positivity
  have hdetW : Wᵀ.det = c0 ^ n * (1 - β) := by
    rw [hW, vs_cong_det, ← hqdef, ht, div_mul_cancel₀ _ hqpos.ne']
  have hdet : Wᵀ.det ≠ 0 := by rw [hdetW]; positivity
  have hform : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (Wᵀ * A k * Wᵀᵀ) *ᵥ v = (1 + θ) * (v ⬝ᵥ Astar (A k) (a k) *ᵥ v) := by
    intro v
    rw [hW, vs_cong_form (A k) hAT (a k) c0 t v, vs_astar_form, vs_bvec_dot _ _ _ hqpos,
      ← hqdef, ← hs, hc0sq]
    have h2b : 2 * t - t ^ 2 * q = 2 / ((n : ℝ) + 1) / q := by
      have e : 2 * β - β ^ 2 = 2 / ((n : ℝ) + 1) := by
        have : 2 * β - β ^ 2 = 1 - (1 - β) ^ 2 := by ring
        rw [this, h1β]; field_simp; ring
      rw [ht, ← e]; field_simp
    rw [h2b]; ring
  have hPDM : (Wᵀ * A k * Wᵀᵀ).PosDef := by
    have hinj : Function.Injective W.mulVec := by
      rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rwa [← det_transpose]
    have := hPD.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, ← transpose_transpose W] at this
  have hsub : LinearOptimization.ellipsoid (x (k + 1)) (A (k + 1)) ⊆
      LinearOptimization.ellipsoid (x (k + 1)) (Wᵀ * A k * Wᵀᵀ) := by
    intro y hy
    have hy' := (mem_ellipsoid_iff_forall (A (k + 1)) hPD1 (x (k + 1)) y).mp hy
    apply (mem_ellipsoid_iff_forall _ hPDM (x (k + 1)) y).mpr
    intro v
    rw [hform]
    exact (hy' v).trans (hround v)
  have hdetle : |Wᵀ.det| ≤ Real.exp (-1 / (4 * (n : ℝ))) := by
    rw [abs_of_pos (by rw [hdetW]; positivity)]
    have hsq : (Wᵀ.det) ^ 2 ≤ (Real.exp (-1 / (4 * (n : ℝ)))) ^ 2 := by
      rw [hdetW, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hc0sq, h1β, ← Real.exp_nat_mul]
      have := vs_real_ineq n hn θ hθ0 hθb
      have e : ((2 : ℕ) : ℝ) * (-1 / (4 * (n : ℝ))) = -1 / (2 * (n : ℝ)) := by
        field_simp; ring
      rw [e]; exact this
    exact (pow_le_pow_iff_left₀ (by rw [hdetW]; positivity) (Real.exp_pos _).le
      two_ne_zero).mp hsq
  calc MeasureTheory.volume (LinearOptimization.ellipsoid (x (k + 1)) (A (k + 1)))
      ≤ MeasureTheory.volume (LinearOptimization.ellipsoid (x (k + 1)) (Wᵀ * A k * Wᵀᵀ)) :=
        MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal |Wᵀ.det| *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) :=
        volume_ellipsoid_congr (A k) Wᵀ hPD hdet (x k) (x (k + 1))
    _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := by
        gcongr
