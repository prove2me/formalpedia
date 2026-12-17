-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.claim_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:57:03.649382+00:00
-- url     : https://prove2.me/submissions/6a5f3d74-488e-4ee1-a34b-4d976beccc00

import Definitions.hex_0c.hex_7b.Def_QuantumSepPoly_Frobenius_DiskNet

open QuantumSepPoly.Frobenius

private lemma entry_le {d : ℕ} (M : Bip d) (i j : Fin d × Fin d) : ‖M i j‖ ≤ maxEntry M := by
  unfold maxEntry
  apply Finset.le_sup'_of_le _ (Finset.mem_univ (some (i, j)))
  exact le_rfl

private lemma maxEntry_nonneg {d : ℕ} (M : Bip d) : 0 ≤ maxEntry M := by
  unfold maxEntry
  apply Finset.le_sup'_of_le _ (Finset.mem_univ none)
  exact le_rfl

private lemma vecSq_nonneg {d : ℕ} (x : Vec d) : 0 ≤ vecSq x :=
  Finset.sum_nonneg (fun a _ => by positivity)

private lemma sum_norm_sq_le {d : ℕ} (x : Vec d) : (∑ a, ‖x a‖) ^ 2 ≤ d * vecSq x := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun a => ‖x a‖)
  simpa [vecSq] using h

/-- `|Q(x,y)| ≤ maxEntry(M) |x|² |y|²`. -/
private lemma Q_bound {d : ℕ} (hd : 0 < d) (M : Bip d) (x y : Vec d) :
    |Q M x y| ≤ maxEntry M * vecSq x * vecSq y := by
  unfold Q productValue
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd2, div_le_iff₀ hd2]
  have hm := maxEntry_nonneg M
  have hsum : ∑ i : Fin d × Fin d, ‖tensorVec x y i‖ = (∑ a, ‖x a‖) * (∑ b, ‖y b‖) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp [tensorVec, norm_mul]
  calc |(∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j).re|
      ≤ ‖∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖tensorVec x y i‖ * maxEntry M * ‖tensorVec x y j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_mul, norm_mul, norm_star]
        have := entry_le M i j
        gcongr
    _ = maxEntry M * (∑ i : Fin d × Fin d, ‖tensorVec x y i‖) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = maxEntry M * ((∑ a, ‖x a‖) ^ 2 * (∑ b, ‖y b‖) ^ 2) := by rw [hsum]; ring
    _ ≤ maxEntry M * ((d * vecSq x) * (d * vecSq y)) := by
        apply mul_le_mul_of_nonneg_left _ hm
        exact mul_le_mul (sum_norm_sq_le x) (sum_norm_sq_le y) (by positivity)
          (by have := vecSq_nonneg x; positivity)
    _ = maxEntry M * vecSq x * vecSq y * (d : ℝ) ^ 2 := by ring

private lemma productValue_smul {d : ℕ} (M : Bip d) (x y : Vec d) (s t : ℝ) :
    productValue M (fun i => (s : ℂ) * x i) (fun i => (t : ℂ) * y i) =
      s ^ 2 * t ^ 2 * productValue M x y := by
  unfold productValue tensorVec
  have key : ∀ i j : Fin d × Fin d,
      star ((s : ℂ) * x i.1 * ((t : ℂ) * y i.2)) * M i j * ((s : ℂ) * x j.1 * ((t : ℂ) * y j.2)) =
        ((s ^ 2 * t ^ 2 : ℝ) : ℂ) * (star (x i.1 * y i.2) * M i j * (x j.1 * y j.2)) := by
    intro i j
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [key, ← Finset.mul_sum, Complex.re_ofReal_mul]

private lemma vecSq_smul {d : ℕ} (x : Vec d) (s : ℝ) :
    vecSq (fun i => (s : ℂ) * x i) = s ^ 2 * vecSq x := by
  unfold vecSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma eq_zero_of_vecSq {d : ℕ} (x : Vec d) (h : vecSq x = 0) : ∀ a, x a = 0 := by
  intro a
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).mp h a
    (Finset.mem_univ a)
  simpa using h2

private lemma normalizeSqrt_of_ne {d : ℕ} (x : Vec d) (hx : vecSq x ≠ 0) :
    normalizeSqrt x = fun i => ((Real.sqrt d / vecNorm x : ℝ) : ℂ) * x i := by
  funext i
  simp only [normalizeSqrt, QuantumSepPoly.Frobenius.normalize, hx, if_false]
  push_cast
  ring

private lemma vecNorm_sq {d : ℕ} (x : Vec d) : vecNorm x ^ 2 = vecSq x :=
  Real.sq_sqrt (vecSq_nonneg x)

private lemma vecSq_normalizeSqrt {d : ℕ} (hd : 0 < d) (x : Vec d) :
    vecSq (normalizeSqrt x) = d := by
  by_cases hx : vecSq x = 0
  · have e : normalizeSqrt x = fun i => ((Real.sqrt d : ℝ) : ℂ) * firstVector d i := by
      funext i
      simp [normalizeSqrt, QuantumSepPoly.Frobenius.normalize, hx]
    rw [e, vecSq_smul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h1 : vecSq (firstVector d) = 1 := by
      unfold vecSq firstVector
      have : ∀ i : Fin d, ‖(if i.val = 0 then (1 : ℂ) else 0)‖ ^ 2 =
          if i = ⟨0, hd⟩ then 1 else 0 := by
        intro i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; simp
        · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [this, hi]
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq']
      simp
    rw [h1, mul_one]
  · rw [normalizeSqrt_of_ne x hx, vecSq_smul, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      vecNorm_sq]
    field_simp

/-- `Q(x,y) = Q(x̃,ỹ) · (|x|²/d) · (|y|²/d)`. -/
private lemma Q_scale {d : ℕ} (hd : 0 < d) (M : Bip d) (x y : Vec d) :
    Q M x y = Q M (normalizeSqrt x) (normalizeSqrt y) * (vecSq x / d) * (vecSq y / d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hx : vecSq x = 0
  · have hx0 := eq_zero_of_vecSq x hx
    have : Q M x y = 0 := by
      unfold Q productValue tensorVec
      simp [hx0]
    rw [this, hx]
    ring
  by_cases hy : vecSq y = 0
  · have hy0 := eq_zero_of_vecSq y hy
    have : Q M x y = 0 := by
      unfold Q productValue tensorVec
      simp [hy0]
    rw [this, hy]
    ring
  rw [normalizeSqrt_of_ne x hx, normalizeSqrt_of_ne y hy]
  unfold Q
  rw [productValue_smul, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), vecNorm_sq,
    vecNorm_sq]
  field_simp

theorem solution (d : ℕ) (hd : 0 < d) (M : Bip d) (γ κ ε lam : ℝ)
    (hM : FlatInput M γ) (hε : 0 < ε) (hlam : 0 < lam)
    (E : Finset ℂ) (hE : IsDiskNet E κ ε) (x y : Vec d)
    (hx : ∀ i, x i ∈ E) (hy : ∀ i, y i ∈ E) :
    Q M (normalizeSqrt x) (normalizeSqrt y) ≥ penalty M lam x y - (γ^2+γ^2*κ^4)/(4*lam) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨_, _, _, hmax⟩ := hM
  have hm0 := maxEntry_nonneg M
  have hmγ : maxEntry M ≤ γ / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hmax
  set q := Q M (normalizeSqrt x) (normalizeSqrt y) with hq
  set a := vecSq x / d with ha
  set b := vecSq y / d with hb
  -- |q| ≤ γ
  have hqγ : |q| ≤ γ := by
    have h := Q_bound hd M (normalizeSqrt x) (normalizeSqrt y)
    rw [vecSq_normalizeSqrt hd, vecSq_normalizeSqrt hd] at h
    calc |q| ≤ maxEntry M * d * d := h
      _ ≤ γ / (d : ℝ) ^ 2 * d * d := by gcongr
      _ = γ := by field_simp
  -- amplitude bounds
  have ha0 : 0 ≤ a := div_nonneg (vecSq_nonneg x) hdpos.le
  have hb0 : 0 ≤ b := div_nonneg (vecSq_nonneg y) hdpos.le
  have haκ : a ≤ κ ^ 2 := by
    rw [ha, div_le_iff₀ hdpos]
    have : vecSq x ≤ ∑ _i : Fin d, κ ^ 2 := by
      unfold vecSq
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 : ‖x i‖ ≤ κ := hE.1 _ (hx i)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp at this
    linarith
  -- the penalty
  have hpen : penalty M lam x y = q * a * b - lam * (a - 1) ^ 2 - lam * (b - 1) ^ 2 := by
    unfold penalty
    rw [Q_scale hd M x y]
  rw [hpen]
  -- elementary inequalities
  have h1 : -(γ * |1 - a| + γ * κ ^ 2 * |1 - b|) ≤ q * (1 - a * b) := by
    have e1 : |1 - a * b| ≤ |1 - a| + κ ^ 2 * |1 - b| := by
      have : 1 - a * b = (1 - a) + a * (1 - b) := by ring
      rw [this]
      calc |(1 - a) + a * (1 - b)| ≤ |1 - a| + |a * (1 - b)| := abs_add_le _ _
        _ = |1 - a| + a * |1 - b| := by rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ |1 - a| + κ ^ 2 * |1 - b| := by gcongr
    have e2 : |q * (1 - a * b)| ≤ γ * (|1 - a| + κ ^ 2 * |1 - b|) := by
      rw [abs_mul]
      exact mul_le_mul hqγ e1 (abs_nonneg _) hγ0
    have e3 := neg_abs_le (q * (1 - a * b))
    nlinarith
  have h2 : γ * |1 - a| ≤ lam * (a - 1) ^ 2 + γ ^ 2 / (4 * lam) := by
    have hs := sq_nonneg (2 * lam * |1 - a| - γ)
    have habs : |1 - a| ^ 2 = (a - 1) ^ 2 := by rw [sq_abs]; ring
    have expand : (2 * lam * |1 - a| - γ) ^ 2 =
        4 * lam ^ 2 * |1 - a| ^ 2 - 4 * lam * γ * |1 - a| + γ ^ 2 := by ring
    rw [expand, habs] at hs
    have key : γ * |1 - a| * (4 * lam) ≤ (lam * (a - 1) ^ 2) * (4 * lam) + γ ^ 2 := by
      linarith
    have : lam * (a - 1) ^ 2 + γ ^ 2 / (4 * lam) = ((lam * (a - 1) ^ 2) * (4 * lam) + γ ^ 2) / (4 * lam) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    exact key
  have h3 : γ * κ ^ 2 * |1 - b| ≤ lam * (b - 1) ^ 2 + γ ^ 2 * κ ^ 4 / (4 * lam) := by
    have hs := sq_nonneg (2 * lam * |1 - b| - γ * κ ^ 2)
    have habs : |1 - b| ^ 2 = (b - 1) ^ 2 := by rw [sq_abs]; ring
    have expand : (2 * lam * |1 - b| - γ * κ ^ 2) ^ 2 =
        4 * lam ^ 2 * |1 - b| ^ 2 - 4 * lam * γ * κ ^ 2 * |1 - b| + γ ^ 2 * κ ^ 4 := by ring
    rw [expand, habs] at hs
    have key : γ * κ ^ 2 * |1 - b| * (4 * lam) ≤ (lam * (b - 1) ^ 2) * (4 * lam) + γ ^ 2 * κ ^ 4 := by
      linarith
    have : lam * (b - 1) ^ 2 + γ ^ 2 * κ ^ 4 / (4 * lam) =
        ((lam * (b - 1) ^ 2) * (4 * lam) + γ ^ 2 * κ ^ 4) / (4 * lam) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    exact key
  have hsplit : (γ ^ 2 + γ ^ 2 * κ ^ 4) / (4 * lam) = γ ^ 2 / (4 * lam) + γ ^ 2 * κ ^ 4 / (4 * lam) := by
    rw [add_div]
  rw [hsplit, ge_iff_le]
  have e4 : q * a * b = q - q * (1 - a * b) := by ring
  rw [e4]
  linarith
