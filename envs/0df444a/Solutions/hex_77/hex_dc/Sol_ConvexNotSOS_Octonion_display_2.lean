-- Prove2me | solution 1 for ConvexNotSOS.Octonion.display_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:45:51.429197+00:00
-- url     : https://prove2.me/submissions/2899f476-9fd8-4f8c-b307-2f8d574cc10e

import Definitions.hex_b5.hex_8c.Def_ConvexNotSOS_Octonion_Forms

open ConvexNotSOS.Octonion MvPolynomial

private def octNormSq (x : Fin 8 → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem oct_norm_nonneg (x : Fin 8 → ℝ) : 0 ≤ octNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem oct_norm_conj (x : Fin 8 → ℝ) : octNormSq (oconj x) = octNormSq x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = 0
  · subst i; simp [oconj]
  · simp [oconj, h]

set_option maxHeartbeats 2000000 in
private theorem oct_norm_mul (x y : Fin 8 → ℝ) :
    octNormSq (omul x y) = octNormSq x * octNormSq y := by
  simp [octNormSq, omul, Rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem form_bounds {k : ℕ} (X : Matrix (Fin 16) (Fin k) ℝ) :
    nx X * ny X ≤ (1 / 4 : ℝ) * (nx X + ny X) ^ 2 ∧
      csForm X ≤ nx X * ny X ∧ 0 ≤ csForm X := by
  let z (j : Fin k) : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 (omul (oconj (xc X j)) (yc X j))
  have hz (j : Fin k) : ‖z j‖ = Real.sqrt (octNormSq (xc X j)) * Real.sqrt (octNormSq (yc X j)) := by
    rw [EuclideanSpace.norm_eq (z j)]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt (octNormSq (omul (oconj (xc X j)) (yc X j))) = _
    rw [oct_norm_mul, oct_norm_conj, Real.sqrt_mul (oct_norm_nonneg _)]
  have hsum : ‖(∑ j, z j)‖ ≤ Real.sqrt (nx X) * Real.sqrt (ny X) := by
    calc
      _ ≤ ∑ j, ‖z j‖ := norm_sum_le _ _
      _ = ∑ j, Real.sqrt (octNormSq (xc X j)) * Real.sqrt (octNormSq (yc X j)) :=
        Finset.sum_congr rfl fun j _ => hz j
      _ ≤ _ := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun j => oct_norm_nonneg (xc X j))
        (fun j => oct_norm_nonneg (yc X j))
  have hnx : 0 ≤ nx X := Finset.sum_nonneg fun j _ => oct_norm_nonneg (xc X j)
  have hny : 0 ≤ ny X := Finset.sum_nonneg fun j _ => oct_norm_nonneg (yc X j)
  have hip : (∑ a, ip X a ^ 2) ≤ nx X * ny X := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsum
    rw [mul_pow, Real.sq_sqrt hnx, Real.sq_sqrt hny] at hsq
    have hsum_z : (∑ j, z j) = (WithLp.toLp 2 (ip X) : EuclideanSpace ℝ (Fin 8)) := by
      rw [ip, WithLp.toLp_sum]
    rw [hsum_z, EuclideanSpace.real_norm_sq_eq] at hsq
    exact hsq
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (nx X - ny X)]
  · exact sub_le_self _ (Finset.sum_nonneg fun a _ => sq_nonneg (ip X a))
  · exact sub_nonneg.mpr hip

private theorem eval_cs {k : ℕ} (X : Matrix (Fin 16) (Fin k) ℝ) :
    evalM X (csPoly k) = csForm X := by
  let φ := MvPolynomial.eval (fun ij : Var k => X ij.1 ij.2)
  have hR (a : Fin 8 → MvPolynomial (Var k) ℝ) :
      (Rmat a).map φ = Rmat (φ ∘ a) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmat]
  have hm (v u : Fin 8 → MvPolynomial (Var k) ℝ) (i : Fin 8) :
      φ (omul v u i) = omul (φ ∘ v) (φ ∘ u) i := by
    simpa only [omul, hR] using RingHom.map_mulVec φ (Rmat u) v i
  have hc (v : Fin 8 → MvPolynomial (Var k) ℝ) :
      φ ∘ oconj v = oconj (φ ∘ v) := by
    funext i
    by_cases h : i = 0 <;> simp [oconj, h]
  have hx (j : Fin k) : φ ∘ xc (Xvar k) j = xc X j := by
    funext i
    simp [φ, xc, Xvar]
  have hy (j : Fin k) : φ ∘ yc (Xvar k) j = yc X j := by
    funext i
    simp [φ, yc, Xvar]
  have hn₁ : φ (nx (Xvar k)) = nx X := by
    simp only [nx, map_sum, map_pow]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (congrFun (hx j) i)
  have hn₂ : φ (ny (Xvar k)) = ny X := by
    simp only [ny, map_sum, map_pow]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (congrFun (hy j) i)
  have hip (i : Fin 8) : φ (ip (Xvar k) i) = ip X i := by
    simp only [ip, Finset.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hm, hc, hx, hy]
  change φ (csForm (Xvar k)) = csForm X
  simp only [csForm, map_sub, map_mul, map_sum, map_pow, hn₁, hn₂, hip]

private theorem sum_rows {k : ℕ} (X : Matrix (Fin 16) (Fin k) ℝ) :
    (∑ ij : Var k, X ij.1 ij.2 ^ 2) = nx X + ny X := by
  rw [Fintype.sum_prod_type_right]
  simp only [nx, ny, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_add_distrib]
  refine (Fin.sum_univ_add (fun i : Fin (8 + 8) => X i j ^ 2)).trans ?_
  congr 1

private noncomputable def twoRows {k : ℕ} (j₀ j₁ : Fin k) (a b : ℝ) : Matrix (Fin 16) (Fin k) ℝ :=
  fun i j => if i.val = 0 ∧ j = j₀ then a else if i.val = 8 ∧ j = j₁ then b else 0

private theorem xc_two_rows {k : ℕ} (j₀ j₁ : Fin k) (a b : ℝ) (j : Fin k) (i : Fin 8) :
    xc (twoRows j₀ j₁ a b) j i = if i = 0 ∧ j = j₀ then a else 0 := by
  have hi : i.val ≠ 8 := by omega
  change (if i.val = 0 ∧ j = j₀ then a else if i.val = 8 ∧ j = j₁ then b else 0) = _
  simp only [hi, false_and, if_false, Fin.val_eq_zero_iff]

private theorem yc_two_rows {k : ℕ} (j₀ j₁ : Fin k) (a b : ℝ) (j : Fin k) (i : Fin 8) :
    yc (twoRows j₀ j₁ a b) j i = if i = 0 ∧ j = j₁ then b else 0 := by
  have h0 : i.val + 8 ≠ 0 := by omega
  have h8 : i.val + 8 = 8 ↔ i.val = 0 := by omega
  change (if i.val + 8 = 0 ∧ j = j₀ then a else if i.val + 8 = 8 ∧ j = j₁ then b else 0) = _
  simp only [h0, h8, false_and, if_false, Fin.val_eq_zero_iff]

private theorem two_rows_values {k : ℕ} (j₀ j₁ : Fin k) (hj : j₀ ≠ j₁) (a b : ℝ) :
    nx (twoRows j₀ j₁ a b) = a ^ 2 ∧ ny (twoRows j₀ j₁ a b) = b ^ 2 ∧
      csForm (twoRows j₀ j₁ a b) = a ^ 2 * b ^ 2 := by
  let X := twoRows j₀ j₁ a b
  have hx : nx X = a ^ 2 := by
    simp [X, nx, xc_two_rows, ite_and, Finset.sum_ite_eq']
  have hy : ny X = b ^ 2 := by
    simp [X, ny, yc_two_rows, ite_and, Finset.sum_ite_eq']
  have hR : Rmat (0 : Fin 8 → ℝ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmat]
  have hcz : oconj (0 : Fin 8 → ℝ) = 0 := by funext i; simp [oconj]
  have term_zero (j : Fin k) : omul (oconj (xc X j)) (yc X j) = 0 := by
    by_cases h : j = j₀
    · have h' : j ≠ j₁ := h ▸ hj
      have hz : yc X j = 0 := by funext i; simp [X, yc_two_rows, h']
      rw [hz, omul, hR, Matrix.zero_mulVec]
    · have hz : xc X j = 0 := by funext i; simp [X, xc_two_rows, h]
      rw [hz, hcz, omul, Matrix.mulVec_zero]
  have hip : ip X = 0 := Finset.sum_eq_zero fun j _ => term_zero j
  refine ⟨hx, hy, ?_⟩
  change csForm X = _
  simp [csForm, hx, hy, hip]

theorem solution (k : ℕ) :
    (∀ X : Matrix (Fin 16) (Fin k) ℝ,
      nx X * ny X ≤ (1 / 4 : ℝ) * (nx X + ny X) ^ 2 ∧
      csForm X ≤ nx X * ny X ∧ 0 ≤ csForm X) ∧
    (2 ≤ k → pmin (csPoly k) = 0 ∧ pmax (csPoly k) = 1 / 4) := by
  refine ⟨form_bounds, ?_⟩
  intro hk
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by intro h; have hh := congrArg Fin.val h; simp [j₀, j₁] at hh
  let S := (fun x => MvPolynomial.eval x (csPoly k)) '' unitSphere (Var k)
  have hbounds (x : ℝ) (hx : x ∈ S) : 0 ≤ x ∧ x ≤ 1 / 4 := by
    rcases hx with ⟨v, hv, rfl⟩
    let X : Matrix (Fin 16) (Fin k) ℝ := fun i j => v (i, j)
    change 0 ≤ evalM X (csPoly k) ∧ evalM X (csPoly k) ≤ 1 / 4
    rw [eval_cs]
    have hsum : nx X + ny X = 1 := (sum_rows X).symm.trans hv
    refine ⟨(form_bounds X).2.2, ?_⟩
    have h := (form_bounds X).2.1.trans (form_bounds X).1
    simpa [hsum] using h
  have hmin : (0 : ℝ) ∈ S := by
    let X := twoRows j₀ j₁ 1 0
    obtain ⟨hx, hy, hc⟩ := two_rows_values j₀ j₁ hne 1 0
    refine ⟨fun ij => X ij.1 ij.2, ?_, ?_⟩
    · change (∑ ij : Var k, X ij.1 ij.2 ^ 2) = 1
      rw [sum_rows]
      norm_num [X, hx, hy]
    · change evalM X (csPoly k) = 0
      rw [eval_cs]
      norm_num [X, hc]
  have hmax : (1 / 4 : ℝ) ∈ S := by
    let r := Real.sqrt (1 / 2)
    have hr : r ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
    let X := twoRows j₀ j₁ r r
    obtain ⟨hx, hy, hc⟩ := two_rows_values j₀ j₁ hne r r
    refine ⟨fun ij => X ij.1 ij.2, ?_, ?_⟩
    · change (∑ ij : Var k, X ij.1 ij.2 ^ 2) = 1
      rw [sum_rows]
      norm_num [X, hx, hy, hr]
    · change evalM X (csPoly k) = 1 / 4
      rw [eval_cs]
      norm_num [X, hc, hr]
  exact ⟨IsLeast.csInf_eq ⟨hmin, fun x hx => (hbounds x hx).1⟩,
    IsGreatest.csSup_eq ⟨hmax, fun x hx => (hbounds x hx).2⟩⟩
