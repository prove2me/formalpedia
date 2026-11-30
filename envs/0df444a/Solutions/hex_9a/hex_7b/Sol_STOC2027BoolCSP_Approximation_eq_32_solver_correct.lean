-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_32_solver_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:51:36.752856+00:00
-- url     : https://prove2.me/submissions/204d9d73-0c30-4f58-a3d0-d95c02770811

import Theorems.hex_fc.hex_aa.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_props
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver

open Matrix STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SDPSolver


-- ===== Sol_sdp_A.lean =====
namespace SDPProof

section S2

variable {K : Type} [Field K]

theorem quad_cons {m : ℕ} (B : Matrix (Fin (m+1)) (Fin (m+1)) K) (hB : B.IsSymm) (t : K) (x : Fin m → K) :
    (Fin.cons t x : Fin (m+1) → K) ⬝ᵥ B *ᵥ (Fin.cons t x) =
      B 0 0 * t * t + 2 * t * (∑ j, B 0 j.succ * x j) +
        x ⬝ᵥ (Matrix.of fun i j => B i.succ j.succ) *ᵥ x := by
  have hs : ∀ i j, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB i) j; simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
  have h1 : ∑ i : Fin m, x i * (B i.succ 0 * t + ∑ j : Fin m, B i.succ j.succ * x j) =
      t * ∑ j : Fin m, B 0 j.succ * x j + ∑ i : Fin m, x i * ∑ j : Fin m, B i.succ j.succ * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hs]; ring
  rw [h1]; ring

theorem quad_rank_one {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (b c : Fin m → K) (a : K) (x : Fin m → K) :
    x ⬝ᵥ (Matrix.of fun i j => A i j - c i * b j / a) *ᵥ x =
      x ⬝ᵥ A *ᵥ x - (∑ i, c i * x i) * (∑ j, b j * x j) / a := by
  have e : (∑ i, c i * x i) * (∑ j, b j * x j) / a = ∑ i, ∑ j, x i * (c i * b j / a * x j) := by
    rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
    Finset.mul_sum]

theorem isSymm_succ {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) K} (hA : A.IsSymm) :
    (Matrix.of fun i j : Fin m => A i.succ j.succ).IsSymm := by
  ext i j; simpa [Matrix.transpose_apply] using (congrFun (congrFun hA j.succ) i.succ).symm

theorem isSymm_schur {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) K} (hA : A.IsSymm) :
    (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).IsSymm := by
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hs i.succ j.succ, hs 0 i.succ, hs j.succ 0]; ring

theorem psdWitness_some : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), A.IsSymm →
    ∀ v, psdWitness m A = some v → v ⬝ᵥ A *ᵥ v < 0
  | 0, A, _, v, h => by simp [psdWitness] at h
  | m + 1, A, hA, v, h => by
    have hs : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
    unfold psdWitness at h
    by_cases h1 : A 0 0 < 0
    · rw [if_pos h1] at h
      cases h
      rw [quad_cons A hA]; simp; linarith
    rw [if_neg h1] at h
    by_cases h2 : A 0 0 = 0
    · rw [if_pos h2] at h
      split at h
      · rename_i j hj
        cases h
        have hb : A 0 j.succ ≠ 0 := by simpa using List.find?_some hj
        rw [quad_cons A hA]
        have e1 : (∑ x : Fin m, A 0 x.succ * (Pi.single j (1:ℚ) : Fin m → ℚ) x) = A 0 j.succ := by
          simp [Pi.single_apply]
        have e2 : (Pi.single j (1:ℚ) : Fin m → ℚ) ⬝ᵥ (Matrix.of fun i j => A i.succ j.succ) *ᵥ
            (Pi.single j (1:ℚ)) = A j.succ j.succ := by
          simp [dotProduct, mulVec, Pi.single_apply]
        rw [e1, e2, h2]
        have e3 : 2 * (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) * A 0 j.succ =
            -(A j.succ j.succ + 1) := by field_simp
        linarith
      · obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [quad_cons A hA]
        have := psdWitness_some m _ (isSymm_succ hA) v' hv'
        simp only [h2]; linarith
    · rw [if_neg h2] at h
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := psdWitness_some m _ (isSymm_schur hA) v' hv'
      have hq := quad_rank_one (Matrix.of fun i j => A i.succ j.succ) (fun j => A 0 j.succ)
        (fun i => A i.succ 0) (A 0 0) v'
      simp only [Matrix.of_apply] at hq
      rw [hq] at ih
      rw [quad_cons A hA]
      have hc : (∑ i, A i.succ 0 * v' i) = ∑ j, A 0 j.succ * v' j :=
        Finset.sum_congr rfl fun i _ => by rw [hs]
      rw [hc] at ih
      set β := ∑ j, A 0 j.succ * v' j
      have e : A 0 0 * (-β / A 0 0) * (-β / A 0 0) + 2 * (-β / A 0 0) * β = -(β * β / A 0 0) := by
        field_simp; ring
      linarith


theorem psdWitness_none : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), A.IsSymm →
    psdWitness m A = none → ∀ x : Fin m → ℝ, 0 ≤ x ⬝ᵥ (A.map (fun q : ℚ => (q : ℝ))) *ᵥ x
  | 0, A, _, h, x => by simp [dotProduct]
  | m + 1, A, hA, h, x => by
    have hs : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
    have hB : (A.map (fun q : ℚ => (q : ℝ))).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, hs]
    rw [← Fin.cons_self_tail x, quad_cons _ hB]
    set t := x 0
    set x' := Fin.tail x
    unfold psdWitness at h
    by_cases h1 : A 0 0 < 0
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : A 0 0 = 0
    · rw [if_pos h2] at h
      split at h
      · cases h
      · rename_i hn
        have hb : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hn j (List.mem_finRange j)
          simpa using this
        have ih := psdWitness_none m _ (isSymm_succ hA) (Option.map_eq_none_iff.mp h) x'
        have e : (Matrix.of fun i j : Fin m => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) =
            (Matrix.of fun i j : Fin m => A i.succ j.succ).map (fun q : ℚ => (q : ℝ)) := by
          ext i j; simp
        rw [e]
        simp [hb, h2]
        exact ih
    · rw [if_neg h2] at h
      have ha : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have ih := psdWitness_none m _ (isSymm_schur hA) (Option.map_eq_none_iff.mp h) x'
      have e : (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).map
            (fun q : ℚ => (q : ℝ)) =
          Matrix.of fun i j : Fin m => (Matrix.of fun i j : Fin m => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) i j
            - (fun i : Fin m => (A i.succ 0 : ℝ)) i * (fun j : Fin m => (A 0 j.succ : ℝ)) j /
              (A 0 0 : ℝ) := by
        ext i j; simp
      rw [e, quad_rank_one] at ih
      have hc : (∑ i, (A i.succ 0 : ℝ) * x' i) = ∑ j, (A 0 j.succ : ℝ) * x' j :=
        Finset.sum_congr rfl fun i _ => by rw [hs]
      simp only [Matrix.map_apply]
      rw [hc] at ih
      set β := ∑ j, (A 0 j.succ : ℝ) * x' j
      set q := x' ⬝ᵥ (Matrix.of fun i j => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) *ᵥ x'
      have har : (0 : ℝ) < A 0 0 := by exact_mod_cast ha
      have e2 : (A 0 0 : ℝ) * t * t + 2 * t * β = A 0 0 * (t + β / A 0 0) ^ 2 - β * β / A 0 0 := by
        field_simp; ring
      rw [e2]
      have : 0 ≤ (A 0 0 : ℝ) * (t + β / A 0 0) ^ 2 := by positivity
      have hq : x' ⬝ᵥ (Matrix.of fun i j : Fin m => (A i.succ j.succ : ℝ)) *ᵥ x' = q := rfl
      linarith


end S2

section S3

theorem sq_add_le_of_weights {u v X Y A B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 ≤ X * A) (hv : v ^ 2 ≤ Y * B) (hAB : A + B ≤ 1) : (u + v) ^ 2 ≤ X + Y := by
  have h1 : (2 * u * v) ^ 2 ≤ (X * B + Y * A) ^ 2 := by
    have : (u * v) ^ 2 ≤ (X * A) * (Y * B) := by
      rw [mul_pow]; exact mul_le_mul hu hv (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (X * B - Y * A)]
  have h2 : 2 * u * v ≤ X * B + Y * A := by
    have := abs_le_of_sq_le_sq' h1 (by positivity)
    exact this.2
  nlinarith [mul_nonneg hX hA, mul_nonneg hY hB]

/-- The whitened two-dimensional core of the central-cut containment. -/
theorem central_cut_scalar {P h m ρ d : ℝ} (hd : 2 ≤ d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hall : ∀ t : ℝ, (P + t * ρ) ^ 2 ≤ h + t ^ 2) :
    (P + m * (ρ - 1 / (d + 1))) ^ 2 ≤
      d ^ 2 / (d ^ 2 - 1) * (h + (1 - 2 / (d + 1)) * m ^ 2) := by
  have hh : P ^ 2 ≤ h := by simpa using hall 0
  -- discriminant
  have hdisc : discrim (1 - ρ ^ 2) (-(2 * P * ρ)) (h - P ^ 2) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have := hall t
    nlinarith
  unfold discrim at hdisc
  have hP : P ^ 2 ≤ h * (1 - ρ ^ 2) := by nlinarith
  have hD : 0 < d ^ 2 - 1 := by nlinarith
  have hd1 : 0 < d + 1 := by linarith
  -- weights
  set A := (ρ - 1 / (d + 1)) ^ 2 * ((d + 1) ^ 2 / d ^ 2) with hAdef
  set B := (1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2) with hBdef
  have hdpos : 0 < d := by linarith
  have hAB : A + B ≤ 1 := by
    rw [hAdef, hBdef]
    have key : ((d + 1) * ρ - 1) ^ 2 + (d ^ 2 - 1) * (1 - ρ ^ 2) ≤ d ^ 2 := by
      nlinarith [mul_nonneg hρ0 (sub_nonneg.mpr hρ1)]
    have e : (ρ - 1 / (d + 1)) ^ 2 * ((d + 1) ^ 2 / d ^ 2) + (1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2) =
        (((d + 1) * ρ - 1) ^ 2 + (d ^ 2 - 1) * (1 - ρ ^ 2)) / d ^ 2 := by
      field_simp
    rw [e, div_le_one (by positivity)]; exact key
  have hX : 0 ≤ d ^ 2 / (d + 1) ^ 2 * m ^ 2 := by positivity
  have hY : 0 ≤ d ^ 2 / (d ^ 2 - 1) * h := by
    have : 0 ≤ h := le_trans (sq_nonneg _) hh
    positivity
  have hu : (m * (ρ - 1 / (d + 1))) ^ 2 ≤ (d ^ 2 / (d + 1) ^ 2 * m ^ 2) * A := by
    rw [hAdef]; apply le_of_eq; field_simp
  have hv : P ^ 2 ≤ (d ^ 2 / (d ^ 2 - 1) * h) * B := by
    rw [hBdef]
    have e : d ^ 2 / (d ^ 2 - 1) * h * ((1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2)) = h * (1 - ρ ^ 2) := by
      field_simp
    rw [e]; exact hP
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by
    rw [hBdef]; exact mul_nonneg (by nlinarith) (div_nonneg hD.le (by positivity))
  have := sq_add_le_of_weights hY hX hB0 hA0 hv hu (by linarith)
  calc (P + m * (ρ - 1 / (d + 1))) ^ 2 ≤ d ^ 2 / (d ^ 2 - 1) * h + d ^ 2 / (d + 1) ^ 2 * m ^ 2 :=
        this
    _ = d ^ 2 / (d ^ 2 - 1) * (h + (1 - 2 / (d + 1)) * m ^ 2) := by
        field_simp; ring



variable {σ : Type} [Fintype σ]

/-- Dual-form ellipsoid membership: `y ∈ E(c, Q)`. -/
def InEll (c : σ → ℝ) (Q : Matrix σ σ ℝ) (y : σ → ℝ) : Prop :=
  ∀ x : σ → ℝ, (x ⬝ᵥ (y - c)) ^ 2 ≤ x ⬝ᵥ Q *ᵥ x

theorem dot_mulVec_comm {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (x a : σ → ℝ) :
    a ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]

theorem quad_add_smul {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (x a : σ → ℝ) (s : ℝ) :
    (x + s • a) ⬝ᵥ Q *ᵥ (x + s • a) =
      x ⬝ᵥ Q *ᵥ x + 2 * s * (x ⬝ᵥ Q *ᵥ a) + s ^ 2 * (a ⬝ᵥ Q *ᵥ a) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_comm hQ x a]; ring

theorem quad_rank_one_update (Q : Matrix σ σ ℝ) (u x : σ → ℝ) (κ ρ n : ℝ) :
    x ⬝ᵥ (Matrix.of fun i j => κ * (Q i j - ρ * (u i * u j) / n)) *ᵥ x =
      κ * (x ⬝ᵥ Q *ᵥ x - ρ * (x ⬝ᵥ u) ^ 2 / n) := by
  have e : (x ⬝ᵥ u) ^ 2 = ∑ i, ∑ j, x i * (u i * u j) * x j := by
    rw [sq, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Central-cut containment in dual form: `E(c,Q) ∩ {aᵀ(y-c) ≥ 0} ⊆ E(c', Q*)`. -/
theorem central_cut {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) {a c y : σ → ℝ} {d : ℝ} (hd : 2 ≤ d)
    (hn : 0 < a ⬝ᵥ Q *ᵥ a) (hy : InEll c Q y) (hcut : 0 ≤ a ⬝ᵥ (y - c)) :
    InEll (c + (1 / ((d + 1) * Real.sqrt (a ⬝ᵥ Q *ᵥ a))) • (Q *ᵥ a))
      (Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
        (Q i j - 2 / (d + 1) * ((Q *ᵥ a) i * (Q *ᵥ a) j) / (a ⬝ᵥ Q *ᵥ a))) y := by
  intro x
  set n := a ⬝ᵥ Q *ᵥ a with hn_def
  set sn := Real.sqrt n
  have hsn : 0 < sn := Real.sqrt_pos.mpr hn
  have hsn2 : sn ^ 2 = n := Real.sq_sqrt hn.le
  set g := x ⬝ᵥ Q *ᵥ x
  set m := x ⬝ᵥ Q *ᵥ a
  set p := x ⬝ᵥ (y - c)
  set r := a ⬝ᵥ (y - c)
  have hL : x ⬝ᵥ (y - (c + (1 / ((d + 1) * sn)) • (Q *ᵥ a))) = p - m / ((d + 1) * sn) := by
    rw [show y - (c + (1 / ((d + 1) * sn)) • (Q *ᵥ a)) = (y - c) - (1 / ((d + 1) * sn)) • (Q *ᵥ a)
      by abel, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [hL, quad_rank_one_update]
  have hall : ∀ s : ℝ, (p + s * r) ^ 2 ≤ g + 2 * s * m + s ^ 2 * n := by
    intro s
    have := hy (x + s • a)
    rw [quad_add_smul hQ, add_dotProduct, smul_dotProduct, smul_eq_mul] at this
    exact this
  have hr2 : r ^ 2 ≤ n := hy a
  set ρ := r / sn
  set m' := m / sn
  have hρ0 : 0 ≤ ρ := div_nonneg hcut hsn.le
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one hsn]
    have : r ≤ |r| := le_abs_self r
    have : |r| ≤ sn := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hr2
    linarith
  have hall' : ∀ t : ℝ, ((p - m' * ρ) + t * ρ) ^ 2 ≤ (g - m' ^ 2) + t ^ 2 := by
    intro t
    have := hall (t / sn - m / n)
    have e1 : p + (t / sn - m / n) * r = (p - m' * ρ) + t * ρ := by
      simp only [ρ, m']; rw [← hsn2]; field_simp; ring
    have e2 : g + 2 * (t / sn - m / n) * m + (t / sn - m / n) ^ 2 * n = (g - m' ^ 2) + t ^ 2 := by
      simp only [m']; rw [← hsn2]; field_simp; ring
    rw [e1, e2] at this; exact this
  have key := central_cut_scalar (m := m') hd hρ0 hρ1 hall'
  have hxu : x ⬝ᵥ (Q *ᵥ a) = m := rfl
  rw [hxu]
  have e3 : p - m / ((d + 1) * sn) = (p - m' * ρ) + m' * (ρ - 1 / (d + 1)) := by
    simp only [m']; field_simp; ring
  have e4 : g - 2 / (d + 1) * m ^ 2 / n = (g - m' ^ 2) + (1 - 2 / (d + 1)) * m' ^ 2 := by
    simp only [m']; rw [← hsn2]; field_simp; ring
  rw [e3, e4]; exact key


end S3

section S4

variable {K : Type} [Field K]

theorem det_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin m =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  set c : Fin (m+1) → K := Fin.cons 0 (fun i => A i.succ 0 / A 0 0) with hc
  set B : Matrix (Fin (m+1)) (Fin (m+1)) K := Matrix.of fun i j => A i j - c i * A 0 j with hB
  have hB0 : ∀ j, B 0 j = A 0 j := by intro j; simp [hB, hc]
  have h1 : A.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc])
    intro i j; rw [hB0]; simp [hB]
  rw [h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := by
    intro i; simp only [hB, hc, Matrix.of_apply, Fin.cons_succ]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, hB0]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, hB, hc, Matrix.of_apply, Fin.cons_succ]
  ring


/-- Schur form of a symmetric quadratic form: with `t = -α/a` the value is the Schur form. -/
theorem quad_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : A.IsSymm) (ha : A 0 0 ≠ 0)
    (t : ℝ) (x : Fin m → ℝ) :
    (Fin.cons t x : Fin (m+1) → ℝ) ⬝ᵥ A *ᵥ (Fin.cons t x) =
      A 0 0 * (t + (∑ j, A 0 j.succ * x j) / A 0 0) ^ 2 +
        x ⬝ᵥ (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) *ᵥ x := by
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
  have hq := quad_rank_one (Matrix.of fun i j : Fin m => A i.succ j.succ) (fun j => A 0 j.succ)
    (fun i => A i.succ 0) (A 0 0) x
  simp only [Matrix.of_apply] at hq
  rw [hq, quad_cons A hA]
  have hc : (∑ i, A i.succ 0 * x i) = ∑ j, A 0 j.succ * x j :=
    Finset.sum_congr rfl fun i _ => by rw [hs]
  rw [hc]
  field_simp
  ring

theorem det_mono_fin : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ), A.IsSymm → B.IsSymm →
    (∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) → (∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) →
    0 < A.det ∧ A.det ≤ B.det
  | 0, A, B, _, _, _, _ => by simp
  | m + 1, A, B, hA, hB, hpos, hle => by
    have ha : 0 < A 0 0 := by
      have := hpos (Fin.cons 1 0) (by intro h; have := congrFun h 0; simp at this)
      rw [quad_cons A hA] at this; simpa using this
    have hb : A 0 0 ≤ B 0 0 := by
      have := hle (Fin.cons 1 0)
      rw [quad_cons A hA, quad_cons B hB] at this; simpa using this
    have hb0 : 0 < B 0 0 := lt_of_lt_of_le ha hb
    set SA := Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
    set SB := Matrix.of fun i j : Fin m => B i.succ j.succ - B i.succ 0 * B 0 j.succ / B 0 0
    have hSApos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ SA *ᵥ x := by
      intro x hx
      have hne : (Fin.cons (-(∑ j, A 0 j.succ * x j) / A 0 0) x : Fin (m+1) → ℝ) ≠ 0 := by
        intro h; apply hx; funext i; have := congrFun h i.succ; simpa using this
      have := hpos _ hne
      rw [quad_schur A hA ha.ne'] at this
      have e : -(∑ j, A 0 j.succ * x j) / A 0 0 + (∑ j, A 0 j.succ * x j) / A 0 0 = 0 := by ring
      rw [e] at this; simpa using this
    have hSle : ∀ x, x ⬝ᵥ SA *ᵥ x ≤ x ⬝ᵥ SB *ᵥ x := by
      intro x
      set t := -(∑ j, B 0 j.succ * x j) / B 0 0
      have h1 := hle (Fin.cons t x)
      rw [quad_schur A hA ha.ne', quad_schur B hB hb0.ne'] at h1
      have e : t + (∑ j, B 0 j.succ * x j) / B 0 0 = 0 := by simp only [t]; ring
      rw [e] at h1
      have : 0 ≤ A 0 0 * (t + (∑ j, A 0 j.succ * x j) / A 0 0) ^ 2 := by positivity
      simp at h1; linarith
    obtain ⟨ih1, ih2⟩ := det_mono_fin m SA SB (isSymm_schur hA) (isSymm_schur hB) hSApos hSle
    rw [det_schur A ha.ne', det_schur B hb0.ne']
    exact ⟨mul_pos ha ih1, mul_le_mul hb ih2 ih1.le hb0.le⟩


variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem quad_reindex (e : σ ≃ Fin (Fintype.card σ)) (A : Matrix σ σ ℝ) (x : Fin (Fintype.card σ) → ℝ) :
    x ⬝ᵥ (reindex e e A) *ᵥ x = (x ∘ e) ⬝ᵥ A *ᵥ (x ∘ e) := by
  simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Function.comp]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

/-- Determinant monotonicity in the Loewner order (for a positive definite smaller matrix). -/
theorem det_mono (A B : Matrix σ σ ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (hle : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) :
    0 < A.det ∧ A.det ≤ B.det := by
  set e := Fintype.equivFin σ
  rw [← det_reindex_self e A, ← det_reindex_self e B]
  apply det_mono_fin
  · show (reindex e e A)ᵀ = reindex e e A
    rw [transpose_reindex, hA]
  · show (reindex e e B)ᵀ = reindex e e B
    rw [transpose_reindex, hB]
  · intro x hx
    rw [quad_reindex]
    apply hpos
    intro h; apply hx; funext i
    have := congrFun h (e.symm i); simpa using this
  · intro x; rw [quad_reindex, quad_reindex]; exact hle _

/-- `Q ⪰ ρ I` with `ρ > 0` gives `det Q ≥ ρ^d`. -/
theorem det_ge_of_ge_smul_one (Q : Matrix σ σ ℝ) (hQ : Qᵀ = Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ∀ x, ρ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x) : ρ ^ Fintype.card σ ≤ Q.det := by
  have h := det_mono (ρ • (1 : Matrix σ σ ℝ)) Q (by simp) hQ ?_ ?_
  · simpa [det_smul] using h.2
  · intro x hx
    have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have : 0 < x ⬝ᵥ x := lt_of_le_of_ne h0 (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
    simpa [smul_mulVec, one_mulVec] using mul_pos hρ this
  · intro x; simpa [smul_mulVec, one_mulVec] using hle x


theorem det_rank_one (Q : Matrix σ σ ℝ) (a : σ → ℝ) (κ ρ : ℝ) (hn : a ⬝ᵥ Q *ᵥ a ≠ 0) :
    (Matrix.of fun i j => κ * (Q i j - ρ * ((Q *ᵥ a) i * (Q *ᵥ a) j) / (a ⬝ᵥ Q *ᵥ a))).det =
      κ ^ Fintype.card σ * ((1 - ρ) * Q.det) := by
  set n := a ⬝ᵥ Q *ᵥ a
  set w : σ → ℝ := (-(ρ / n)) • a
  have hM : (Matrix.of fun i j => κ * (Q i j - ρ * ((Q *ᵥ a) i * (Q *ᵥ a) j) / n)) =
      κ • (Q * (1 + replicateCol Unit w * replicateRow Unit (Q *ᵥ a))) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, w, Pi.smul_apply, smul_eq_mul]
    have : ∑ x, Q i x * (-(ρ / n) * a x) = -(ρ / n) * (Q *ᵥ a) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this]; ring
  rw [hM, det_smul, det_mul, det_one_add_replicateCol_mul_replicateRow]
  have : (Q *ᵥ a) ⬝ᵥ w = -(ρ / n) * n := by
    simp only [w, dotProduct_smul, smul_eq_mul, n, dotProduct_comm]
  rw [this]; field_simp; ring


end S4

section S5

theorem pow_le_inv_of_bernoulli {y : ℝ} (N : ℕ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hNy : (N : ℝ) * y < 1) :
    (1 + y) ^ N ≤ 1 / (1 - N * y) := by
  have h1 : 1 + N * (-y) ≤ (1 + -y) ^ N := one_add_mul_le_pow (by linarith) N
  have h2 : (1 + y) ^ N * (1 - y) ^ N ≤ 1 := by
    rw [← mul_pow]
    have : (1 + y) * (1 - y) = 1 - y ^ 2 := by ring
    rw [this]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos : 0 < 1 - N * y := by linarith
  rw [le_div_iff₀ hpos]
  have h3 : 1 - N * y ≤ (1 - y) ^ N := by simpa [sub_eq_add_neg] using h1
  have h4 : 0 ≤ (1 + y) ^ N := pow_nonneg (by linarith) N
  nlinarith

/-- One-step determinant factor of the rounded central cut. -/
theorem step_factor (N : ℕ) (hN : 2 ≤ N) :
    (1 + 3 * (1 / (12 * (N : ℝ) ^ 2))) ^ N * (((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) ^ N *
      (1 - 2 / ((N : ℝ) + 1))) ≤ (2 * N + 1) / (2 * N + 2) := by
  set d : ℝ := (N : ℝ) with hd
  have hd2 : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast hN
  have hdpos : 0 < d := by linarith
  -- (d²/(d²-1))^N ≤ d/(d-1)
  have hA : (d ^ 2 / (d ^ 2 - 1)) ^ N ≤ d / (d - 1) := by
    have hb : 1 + N * (-(1 / d ^ 2)) ≤ (1 + -(1 / d ^ 2)) ^ N :=
      one_add_mul_le_pow (by
        have : 1 / d ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith) N
    rw [← hd] at hb
    have e1 : 1 + d * (-(1 / d ^ 2)) = (d - 1) / d := by field_simp; ring
    have e2 : 1 + -(1 / d ^ 2) = (d ^ 2 - 1) / d ^ 2 := by field_simp; ring
    rw [e1, e2] at hb
    have hpos : 0 < (d - 1) / d := by apply div_pos <;> linarith
    have : (d ^ 2 / (d ^ 2 - 1)) ^ N = 1 / ((d ^ 2 - 1) / d ^ 2) ^ N := by
      rw [one_div, ← inv_pow, inv_div]
    have hq : 0 < (d ^ 2 - 1) / d ^ 2 := div_pos (by nlinarith) (by positivity)
    rw [this, div_le_div_iff₀ (pow_pos hq N) (by linarith)]
    have : d / (d - 1) = 1 / ((d - 1) / d) := by field_simp
    calc 1 * (d - 1) ≤ d * ((d ^ 2 - 1) / d ^ 2) ^ N := by
          have := mul_le_mul_of_nonneg_left hb hdpos.le
          rw [mul_div_cancel₀ _ hdpos.ne'] at this; linarith
      _ = _ := by ring
  -- (1 + 1/(4d²))^N ≤ 4d/(4d-1)
  have hB : (1 + 3 * (1 / (12 * d ^ 2))) ^ N ≤ 4 * d / (4 * d - 1) := by
    have e : 3 * (1 / (12 * d ^ 2)) = 1 / (4 * d ^ 2) := by field_simp; ring
    rw [e]
    have h := pow_le_inv_of_bernoulli (y := 1 / (4 * d ^ 2)) N (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by
      rw [← hd]; rw [show d * (1 / (4 * d ^ 2)) = 1 / (4 * d) by field_simp]
      rw [div_lt_one (by positivity)]; linarith)
    rw [← hd] at h
    have e2 : 1 / (1 - d * (1 / (4 * d ^ 2))) = 4 * d / (4 * d - 1) := by
      field_simp
    rw [e2] at h; exact h
  have hC : (0 : ℝ) ≤ 1 - 2 / (d + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h0A : 0 ≤ (d ^ 2 / (d ^ 2 - 1)) ^ N := by
    apply pow_nonneg; apply div_nonneg (by positivity); nlinarith
  calc (1 + 3 * (1 / (12 * d ^ 2))) ^ N * ((d ^ 2 / (d ^ 2 - 1)) ^ N * (1 - 2 / (d + 1)))
      ≤ 4 * d / (4 * d - 1) * (d / (d - 1) * (1 - 2 / (d + 1))) := by
        apply mul_le_mul hB (mul_le_mul_of_nonneg_right hA hC) (mul_nonneg h0A hC)
        apply div_nonneg <;> linarith
    _ ≤ (2 * d + 1) / (2 * d + 2) := by
        have h1 : 0 < d - 1 := by linarith
        have h2 : 0 < 4 * d - 1 := by linarith
        have h3 : 0 < d + 1 := by linarith
        have e : 4 * d / (4 * d - 1) * (d / (d - 1) * (1 - 2 / (d + 1))) =
            4 * d ^ 2 / ((4 * d - 1) * (d + 1)) := by
          field_simp; ring
        rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith

theorem gamma_pow_le_half (N : ℕ) :
    (((2 * N + 1 : ℝ)) / (2 * N + 2)) ^ (2 * N + 2) ≤ 1 / 2 := by
  have hb := one_add_mul_le_pow (a := 1 / (2 * (N : ℝ) + 1)) (by
    have : 0 ≤ 1 / (2 * (N : ℝ) + 1) := by positivity
    linarith) (2 * N + 2)
  have e : (1 : ℝ) + 1 / (2 * N + 1) = (2 * N + 2) / (2 * N + 1) := by field_simp; ring
  rw [e] at hb
  have h2 : (2 : ℝ) ≤ ((2 * N + 2) / (2 * N + 1)) ^ (2 * N + 2) := by
    have : (1 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) * (1 / (2 * N + 1)) := by
      push_cast; rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  have e2 : ((2 * N + 1 : ℝ) / (2 * N + 2)) ^ (2 * N + 2) =
      1 / ((2 * N + 2) / (2 * N + 1)) ^ (2 * N + 2) := by
    rw [one_div, ← inv_pow, inv_div]
  rw [e2, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith


end S5

section S7

theorem dyRound_le (p : ℕ) (x : ℚ) : dyRound p x ≤ x := by
  unfold dyRound
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_dyRound (p : ℕ) (x : ℚ) : x - 1 / 2 ^ p < dyRound p x := by
  unfold dyRound
  rw [lt_div_iff₀ (by positivity)]
  have := Int.lt_floor_add_one (x * 2 ^ p)
  have e : (x - 1 / 2 ^ p) * 2 ^ p = x * 2 ^ p - 1 := by field_simp
  rw [e]; linarith

theorem abs_dyRound_sub (p : ℕ) (x : ℚ) : |((dyRound p x : ℚ) : ℝ) - (x : ℝ)| ≤ 1 / 2 ^ p := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  rw [abs_le]
  constructor
  · have : ((x - 1 / 2 ^ p : ℚ) : ℝ) ≤ (dyRound p x : ℝ) := by exact_mod_cast h2.le
    push_cast at this; linarith
  · have : ((dyRound p x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) ≤ 1 / 2 ^ p := by positivity
    linarith

theorem sqrtLow_spec (p : ℕ) {x : ℚ} (hx : 0 < x) :
    0 < sqrtLow p x ∧ sqrtLow p x ^ 2 ≤ x ∧ x ≤ (sqrtLow p x * (1 + 1 / 2 ^ p)) ^ 2 := by
  unfold sqrtLow
  set N := x.num.toNat * x.den * 4 ^ p with hN
  set r := Nat.sqrt N
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hnumN : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have hnum1 : 1 ≤ x.num.toNat := by omega
  have hden : 1 ≤ x.den := x.den_pos
  have hN4 : 4 ^ p ≤ N := by
    rw [hN]
    calc 4 ^ p = 1 * 1 * 4 ^ p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum1 hden)
  have hr : 2 ^ p ≤ r := by
    rw [Nat.le_sqrt]
    calc 2 ^ p * 2 ^ p = 4 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ N := hN4
  have hr2 : r * r ≤ N := Nat.sqrt_le N
  have hr3 : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
  have hxq : x = (x.num.toNat : ℚ) / x.den := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast hnumN]
    exact (Rat.num_div_den x).symm
  -- cast facts
  have hrQ : (2 : ℚ) ^ p ≤ r := by exact_mod_cast hr
  have hr2Q : (r : ℚ) * r ≤ (x.num.toNat : ℚ) * x.den * 4 ^ p := by exact_mod_cast hr2
  have hr3Q : (x.num.toNat : ℚ) * x.den * 4 ^ p < ((r : ℚ) + 1) * ((r : ℚ) + 1) := by
    exact_mod_cast hr3
  have hd0 : (0 : ℚ) < x.den := by exact_mod_cast hden
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have h4p : (4 : ℚ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  rw [h4p] at hr2Q hr3Q
  set Dd : ℚ := (x.den : ℚ) with hDd
  set A : ℚ := (x.num.toNat : ℚ) with hA
  clear_value Dd A
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hxq, div_pow, div_le_div_iff₀ (by positivity) hd0]
    have e : A * (2 ^ p * Dd) ^ 2 =
        ((A : ℚ) * Dd * (2 ^ p * 2 ^ p)) * Dd := by ring
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right hr2Q hd0.le
  · rw [hxq, div_le_iff₀ hd0]
    have e : ((r : ℚ) / (2 ^ p * Dd) * (1 + 1 / 2 ^ p)) ^ 2 * Dd =
        ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 / (2 ^ p * 2 ^ p * Dd) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (r : ℚ) + 1 ≤ r * (1 + 1 / 2 ^ p) := by
      have : (1 : ℚ) ≤ r * (1 / 2 ^ p) := by rw [mul_one_div, le_div_iff₀ h2p]; linarith
      linarith
    have h2 : ((r : ℚ) + 1) * ((r : ℚ) + 1) ≤ ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h1 (by positivity) (by positivity)
    have h3 : A * Dd * (2 ^ p * 2 ^ p) * Dd ≤
        ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd := mul_le_mul_of_nonneg_right hr3Q.le hd0.le
    calc A * (2 ^ p * 2 ^ p * Dd)
        = A * Dd * (2 ^ p * 2 ^ p) * Dd / Dd := by field_simp
      _ ≤ ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd / Dd := by
          exact div_le_div_of_nonneg_right h3 hd0.le
      _ = ((r : ℚ) + 1) * ((r : ℚ) + 1) := by field_simp
      _ ≤ _ := h2


end S7

end SDPProof

-- ===== Sol_sdp_C.lean =====
namespace SDPProof
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def castV (v : σ → ℚ) : σ → ℝ := fun i => (v i : ℝ)
def castM (Q : Matrix σ σ ℚ) : Matrix σ σ ℝ := Q.map (fun q => (q : ℝ))

omit [DecidableEq σ] in
lemma castM_mulVec (Q : Matrix σ σ ℚ) (a : σ → ℚ) : castM Q *ᵥ castV a = castV (Q *ᵥ a) := by
  ext i; simp [castM, castV, mulVec, dotProduct]

omit [DecidableEq σ] in
lemma castV_dot (a b : σ → ℚ) : castV a ⬝ᵥ castV b = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [castV, dotProduct]

omit [DecidableEq σ] in
lemma cs_psd {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ Q *ᵥ x) (x a : σ → ℝ) :
    (x ⬝ᵥ Q *ᵥ a) ^ 2 ≤ (x ⬝ᵥ Q *ᵥ x) * (a ⬝ᵥ Q *ᵥ a) := by
  have h := discrim_le_zero (a := a ⬝ᵥ Q *ᵥ a) (b := 2 * (x ⬝ᵥ Q *ᵥ a)) (c := x ⬝ᵥ Q *ᵥ x) (by
    intro s
    have := hpsd (x + s • a)
    rw [quad_add_smul hQ] at this
    linarith)
  unfold discrim at h
  nlinarith

omit [DecidableEq σ] in
lemma l1_sq_le (x : σ → ℝ) : (∑ i, |x i|) ^ 2 ≤ Fintype.card σ * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have e : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [e]; exact h

omit [DecidableEq σ] in
lemma dot_sq_le_of_abs (x δ : σ → ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i, |δ i| ≤ e) :
    (x ⬝ᵥ δ) ^ 2 ≤ e ^ 2 * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have h1 : |x ⬝ᵥ δ| ≤ e * ∑ i, |x i| := by
    unfold dotProduct
    calc |∑ i, x i * δ i| ≤ ∑ i, |x i * δ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| * e := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
      _ = e * ∑ i, |x i| := by rw [← Finset.sum_mul, mul_comm]
  have h2 : (x ⬝ᵥ δ) ^ 2 ≤ (e * ∑ i, |x i|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (x ⬝ᵥ δ) ^ 2 ≤ (e * ∑ i, |x i|) ^ 2 := h2
    _ = e ^ 2 * (∑ i, |x i|) ^ 2 := by ring
    _ ≤ e ^ 2 * (Fintype.card σ * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (l1_sq_le x) (by positivity)

omit [DecidableEq σ] in
lemma quad_err (x : σ → ℝ) (R : Matrix σ σ ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |R i j| ≤ e) :
    |x ⬝ᵥ R *ᵥ x| ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have e1 : x ⬝ᵥ R *ᵥ x = ∑ i, ∑ j, x i * R i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have e2 : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by rw [sq, Finset.sum_mul_sum]
  have h1 : |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have := h i j
    have h0 : 0 ≤ |x i| * |x j| := by positivity
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  calc |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := h1
    _ ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (l1_sq_le x) he

lemma sq_add_le_of_sq {u v e1 e2 q : ℝ} (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hq : 0 ≤ q)
    (hu : u ^ 2 ≤ e1 ^ 2 * q) (hv : v ^ 2 ≤ e2 ^ 2 * q) : (u + v) ^ 2 ≤ (e1 + e2) ^ 2 * q := by
  have h1 : (u * v) ^ 2 ≤ (e1 * e2 * q) ^ 2 := by
    rw [mul_pow]
    calc u ^ 2 * v ^ 2 ≤ (e1 ^ 2 * q) * (e2 ^ 2 * q) :=
          mul_le_mul hu hv (sq_nonneg _) (by positivity)
      _ = (e1 * e2 * q) ^ 2 := by ring
  have h2 : u * v ≤ e1 * e2 * q := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  nlinarith

omit [DecidableEq σ] in
lemma ell_shift {c δ y : σ → ℝ} {Q : Matrix σ σ ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hy : InEll c Q y)
    (hδ : ∀ x, (x ⬝ᵥ δ) ^ 2 ≤ ε ^ 2 * (x ⬝ᵥ Q *ᵥ x)) :
    ∀ x, (x ⬝ᵥ (y - (c + δ))) ^ 2 ≤ (1 + ε) ^ 2 * (x ⬝ᵥ Q *ᵥ x) := by
  intro x
  have h1 := hy x
  have hq : 0 ≤ x ⬝ᵥ Q *ᵥ x := le_trans (sq_nonneg _) h1
  have e : x ⬝ᵥ (y - (c + δ)) = x ⬝ᵥ (y - c) + (-(x ⬝ᵥ δ)) := by
    rw [show y - (c + δ) = (y - c) - δ by abel, dotProduct_sub]; ring
  rw [e]
  exact sq_add_le_of_sq zero_le_one hε hq (by simpa using h1) (by simpa using hδ x)


lemma cutUpdate_eq (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : 0 < a ⬝ᵥ Q *ᵥ a) :
    cutUpdate p c Q a =
      (fun i => dyRound p (c i + (Q *ᵥ a) i /
          (((Fintype.card σ : ℚ) + 1) * sqrtLow p (a ⬝ᵥ Q *ᵥ a))),
        Matrix.of fun i j => dyRound p ((1 + 2 * slack (Fintype.card σ)) * qStar Q a i j)) := by
  simp only [cutUpdate]
  rw [if_neg (not_le.mpr hn)]

omit [DecidableEq σ] in
lemma castM_qStar (Q : Matrix σ σ ℚ) (a : σ → ℚ) :
    castM (qStar Q a) = Matrix.of fun i j => (Fintype.card σ : ℝ) ^ 2 / ((Fintype.card σ : ℝ) ^ 2 - 1) *
      (castM Q i j - 2 / ((Fintype.card σ : ℝ) + 1) * ((castM Q *ᵥ castV a) i * (castM Q *ᵥ castV a) j) /
        (castV a ⬝ᵥ castM Q *ᵥ castV a)) := by
  ext i j
  simp only [castM_mulVec, castV_dot]
  simp [castM, qStar, castV]

omit [DecidableEq σ] in
lemma qStar_symm {Q : Matrix σ σ ℚ} (hQ : Qᵀ = Q) (a : σ → ℚ) (i j : σ) :
    qStar Q a j i = qStar Q a i j := by
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ i) j; simpa [Matrix.transpose_apply] using this
  simp only [qStar, Matrix.of_apply, this, mul_comm ((Q *ᵥ a) j)]


lemma eps_bound {e β : ℝ} (h0 : 0 ≤ e) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (he : e ≤ β / 6) :
    (1 + (e + β / 6)) ^ 2 ≤ 1 + β := by
  have hε1 : e + β / 6 ≤ β / 3 := by linarith
  have hε0 : 0 ≤ e + β / 6 := by positivity
  have hε2 : (e + β / 6) ^ 2 ≤ (e + β / 6) * (1 / 3) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hε0
  nlinarith

/-- One rounded central-cut step: symmetry, a lower eigenvalue bound, determinant decay, and
containment of the cut half-ellipsoid. -/
theorem cut_step (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hQℓ : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x) (ha : a ≠ 0)
    (hA : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ≤ (slack (Fintype.card σ) : ℝ) * (ℓ / 4))
    (hB : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ^ 2 ≤ ((slack (Fintype.card σ) : ℝ) / 6) ^ 2 * (ℓ / 4))
    (hC : (1 : ℝ) / 2 ^ p ≤ (slack (Fintype.card σ) : ℝ) / 6) :
    (cutUpdate p c Q a).2ᵀ = (cutUpdate p c Q a).2 ∧
    (∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (cutUpdate p c Q a).2 *ᵥ x) ∧
    (castM (cutUpdate p c Q a).2).det ≤
      (2 * (Fintype.card σ : ℝ) + 1) / (2 * (Fintype.card σ : ℝ) + 2) * (castM Q).det ∧
    ∀ y, InEll (castV c) (castM Q) y → 0 ≤ castV a ⬝ᵥ (y - castV c) →
      InEll (castV (cutUpdate p c Q a).1) (castM (cutUpdate p c Q a).2) y := by
  set N := Fintype.card σ with hN
  set d : ℝ := (N : ℝ) with hd_def
  have hd2 : (2 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  set β : ℝ := (slack N : ℝ) with hβ
  have hβv : β = 1 / (12 * d ^ 2) := by rw [hβ]; simp [slack, hd_def]
  have hβ0 : 0 < β := by rw [hβv]; positivity
  have hβ1 : β ≤ 1 := by rw [hβv, div_le_one (by positivity)]; nlinarith
  set Qr := castM Q with hQr
  set ar := castV a with har
  have hQrs : Qrᵀ = Qr := by
    rw [hQr]; ext i j; simp [castM, Matrix.transpose_apply]
    have := congrFun (congrFun hQs i) j; simpa [Matrix.transpose_apply] using this
  have hQpsd : ∀ x, 0 ≤ x ⬝ᵥ Qr *ᵥ x := fun x =>
    le_trans (mul_nonneg hℓ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hQℓ x)
  -- n > 0
  have har0 : ar ≠ 0 := by
    intro h; apply ha; funext i; have := congrFun h i; simpa [har, castV] using this
  have haa : 0 < ar ⬝ᵥ ar := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (ar i))
    (fun h => har0 (dotProduct_self_eq_zero.mp h.symm))
  set nr := ar ⬝ᵥ Qr *ᵥ ar with hnr
  have hnr0 : 0 < nr := lt_of_lt_of_le (mul_pos hℓ haa) (hQℓ ar)
  have hnq : nr = ((a ⬝ᵥ Q *ᵥ a : ℚ) : ℝ) := by rw [hnr, hQr, har, castM_mulVec, castV_dot]
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := by exact_mod_cast (hnq ▸ hnr0)
  rw [cutUpdate_eq p c Q a hn]
  simp only
  -- Q* facts
  set ur := Qr *ᵥ ar with hur
  set Qs := castM (qStar Q a) with hQs_def
  have hQs_eq : Qs = Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
      (Qr i j - 2 / (d + 1) * (ur i * ur j) / nr) := castM_qStar Q a
  have hqs : ∀ x, x ⬝ᵥ Qs *ᵥ x = d ^ 2 / (d ^ 2 - 1) * (x ⬝ᵥ Qr *ᵥ x - 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr) := by
    intro x; rw [hQs_eq]
    have := quad_rank_one_update Qr ur x (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) nr
    simpa [mul_div_assoc] using this
  have hcs : ∀ x, (x ⬝ᵥ ur) ^ 2 ≤ (x ⬝ᵥ Qr *ᵥ x) * nr := fun x => cs_psd hQrs hQpsd x ar
  have hD1 : 0 < d ^ 2 - 1 := by nlinarith
  have hqs_lo : ∀ x, (d / (d + 1)) ^ 2 * (x ⬝ᵥ Qr *ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    rw [hqs]
    have h1 : (x ⬝ᵥ ur) ^ 2 / nr ≤ x ⬝ᵥ Qr *ᵥ x := by rw [div_le_iff₀ hnr0]; exact hcs x
    have e : (d / (d + 1)) ^ 2 = d ^ 2 / (d ^ 2 - 1) * (1 - 2 / (d + 1)) := by
      field_simp; ring
    rw [e]
    have h2 : 0 ≤ d ^ 2 / (d ^ 2 - 1) := by positivity
    have h3 : 0 ≤ 2 / (d + 1) := by positivity
    have : 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr ≤ 2 / (d + 1) * (x ⬝ᵥ Qr *ᵥ x) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  have hquarter : (1 : ℝ) / 4 ≤ (d / (d + 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  have hqs_ℓ : ∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    have h1 := hqs_lo x
    have h2 := hQℓ x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h3 : 0 ≤ x ⬝ᵥ Qr *ᵥ x := hQpsd x
    nlinarith
  have hg4 : ∀ x, x ⬝ᵥ Qr *ᵥ x ≤ 4 * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x; have := hqs_lo x; have := hQpsd x; nlinarith
  -- rounded shape matrix
  set Q2 : Matrix σ σ ℚ := Matrix.of fun i j => dyRound p ((1 + 2 * slack N) * qStar Q a i j) with hQ2
  set R : Matrix σ σ ℝ := castM Q2 - (1 + 2 * β) • Qs with hR
  have hRb : ∀ i j, |R i j| ≤ 1 / 2 ^ p := by
    intro i j
    have := abs_dyRound_sub p ((1 + 2 * slack N) * qStar Q a i j)
    simpa [hR, castM, hQ2, hQs_def, hβ] using this
  have hRq : ∀ x, |x ⬝ᵥ R *ᵥ x| ≤ β * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x
    have h1 : |x ⬝ᵥ R *ᵥ x| ≤ 1 / 2 ^ p * (d * (x ⬝ᵥ x)) := quad_err x R (by positivity) hRb
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h2 : 1 / 2 ^ p * (d * (x ⬝ᵥ x)) ≤ β * (ℓ / 4) * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_right hA hxx
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) hβ0.le
    nlinarith
  have hQ2q : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x = (1 + 2 * β) * (x ⬝ᵥ Qs *ᵥ x) + x ⬝ᵥ R *ᵥ x := by
    intro x
    have : castM Q2 = (1 + 2 * β) • Qs + R := by rw [hR]; abel
    rw [this, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ2lo : ∀ x, (1 + β) * (x ⬝ᵥ Qs *ᵥ x) ≤ x ⬝ᵥ castM Q2 *ᵥ x := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).1; linarith
  have hQ2hi : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x ≤ (1 + 3 * β) * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).2; linarith
  have hQs_nonneg : ∀ x, 0 ≤ x ⬝ᵥ Qs *ᵥ x := fun x =>
    le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hqs_ℓ x)
  have hQ2s : Q2ᵀ = Q2 := by
    ext i j
    simp only [hQ2, Matrix.transpose_apply, Matrix.of_apply, qStar_symm hQs]
  refine ⟨hQ2s, ?_, ?_, ?_⟩
  · intro x
    have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
    nlinarith
  · -- determinant
    have hQ2rs : (castM Q2)ᵀ = castM Q2 := by
      ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
      rw [← Matrix.transpose_apply Q2 i j, hQ2s]
    have hQss : Qsᵀ = Qs := by
      rw [hQs_def]; ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
      rw [qStar_symm hQs]
    have hmono := det_mono (castM Q2) ((1 + 3 * β) • Qs) hQ2rs (by rw [transpose_smul, hQss])
      (fun x hx => by
        have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
          (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
        have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
        have : 0 < ℓ / 4 * (x ⬝ᵥ x) := by positivity
        nlinarith)
      (fun x => by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact hQ2hi x)
    have hdetQs : Qs.det = (d ^ 2 / (d ^ 2 - 1)) ^ N * ((1 - 2 / (d + 1)) * Qr.det) := by
      have := det_rank_one Qr ar (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) hnr0.ne'
      rw [← hur] at this
      rw [← hnr] at this
      rw [hQs_eq]; exact this
    have hdetQr : 0 < Qr.det := lt_of_lt_of_le (pow_pos hℓ _) (det_ge_of_ge_smul_one Qr hQrs hℓ hQℓ)
    have hfac := step_factor N hd
    rw [← hd_def, ← hβv] at hfac
    calc (castM Q2).det ≤ ((1 + 3 * β) • Qs).det := hmono.2
      _ = (1 + 3 * β) ^ N * ((d ^ 2 / (d ^ 2 - 1)) ^ N * (1 - 2 / (d + 1))) * Qr.det := by
          rw [det_smul, hdetQs]; ring
      _ ≤ (2 * d + 1) / (2 * d + 2) * Qr.det := mul_le_mul_of_nonneg_right hfac hdetQr.le
  · -- containment
    intro y hy hcut
    have h1 := central_cut hQrs hd2 hnr0 hy hcut
    rw [← hur, ← hnr, ← hQs_eq] at h1
    -- square root facts
    obtain ⟨hs0, hs1, hs2⟩ := sqrtLow_spec p hn
    set sq := sqrtLow p (a ⬝ᵥ Q *ᵥ a) with hsq
    set s : ℝ := (sq : ℝ) with hs
    have hs0' : 0 < s := by rw [hs]; exact_mod_cast hs0
    have hs1' : s ^ 2 ≤ nr := by rw [hs, hnq]; exact_mod_cast hs1
    have hs2' : nr ≤ (s * (1 + 1 / 2 ^ p)) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hs2
      push_cast at this; rw [hs, hnq]; exact this
    set sr := Real.sqrt nr with hsr
    have hsr0 : 0 < sr := Real.sqrt_pos.mpr hnr0
    have hsr2 : sr ^ 2 = nr := Real.sq_sqrt hnr0.le
    have hssr : s ≤ sr := Real.le_sqrt_of_sq_le hs1'
    have hsrs : sr ≤ s * (1 + 1 / 2 ^ p) := by
      rw [hsr]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hs2'⟩
    set μ : ℝ := 1 / ((d + 1) * sr) with hμ
    set c1 : σ → ℝ := castV c + μ • ur with hc1
    set c2 : σ → ℚ := fun i => dyRound p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) with hc2
    set δ1 : σ → ℝ := (1 / ((d + 1) * s) - μ) • ur with hδ1
    set δ2 : σ → ℝ := castV c2 - (castV c + (1 / ((d + 1) * s)) • ur) with hδ2
    have hc2eq : castV c2 = c1 + (δ1 + δ2) := by
      rw [hc1, hδ1, hδ2]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hurq : ∀ i, ur i = (((Q *ᵥ a) i : ℚ) : ℝ) := by
      intro i; rw [hur, hQr, har, castM_mulVec]; rfl
    have hδ2b : ∀ i, |δ2 i| ≤ 1 / 2 ^ p := by
      intro i
      have := abs_dyRound_sub p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq))
      have e : δ2 i = ((dyRound p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) : ℚ) : ℝ) -
          (((c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) : ℚ) : ℝ) := by
        rw [hδ2]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castV, hc2,
          hurq i, hs, hd_def]
        push_cast; ring
      rw [e]; exact this
    have hε2 : ∀ x, (x ⬝ᵥ δ2) ^ 2 ≤ (β / 6) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      have h := dot_sq_le_of_abs x δ2 (by positivity) hδ2b
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      have h2 : (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) ≤ (β / 6) ^ 2 * (ℓ / 4) * (x ⬝ᵥ x) := by
        have := mul_le_mul_of_nonneg_right hB hxx
        calc (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) = d * (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ x) := by ring
          _ ≤ _ := this
      have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) (sq_nonneg (β / 6))
      have h' : (x ⬝ᵥ δ2) ^ 2 ≤ (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) := h
      calc (x ⬝ᵥ δ2) ^ 2 ≤ (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) := h'
        _ ≤ (β / 6) ^ 2 * (ℓ / 4) * (x ⬝ᵥ x) := h2
        _ = (β / 6) ^ 2 * (ℓ / 4 * (x ⬝ᵥ x)) := by ring
        _ ≤ _ := h3
    clear_value δ2 c2 c1
    clear_value μ δ1 sr s sq
    have hε1 : ∀ x, (x ⬝ᵥ δ1) ^ 2 ≤ (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      have e : x ⬝ᵥ δ1 = (sr - s) / ((d + 1) * s * sr) * (x ⬝ᵥ ur) := by
        rw [hδ1, dotProduct_smul, smul_eq_mul, hμ]; field_simp
      rw [e, mul_pow]
      have hg := hcs x
      rw [← hsr2] at hg
      have hq := hg4 x
      have hQx := hQpsd x
      have hr1 : (sr - s) / s ≤ 1 / 2 ^ p := by
        rw [div_le_iff₀ hs0']
        have : s * (1 + 1 / 2 ^ p) = s + 1 / 2 ^ p * s := by ring
        linarith
      have hr0 : 0 ≤ (sr - s) / s := div_nonneg (by linarith) hs0'.le
      have hr2 : ((sr - s) / s) ^ 2 ≤ (1 / 2 ^ p) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
      have e2 : ((sr - s) / ((d + 1) * s * sr)) ^ 2 * (x ⬝ᵥ ur) ^ 2 =
          ((sr - s) / s) ^ 2 * ((x ⬝ᵥ ur) ^ 2 / sr ^ 2) / (d + 1) ^ 2 := by
        field_simp
      rw [e2]
      have hu : (x ⬝ᵥ ur) ^ 2 / sr ^ 2 ≤ x ⬝ᵥ Qr *ᵥ x := by
        rw [div_le_iff₀ (by positivity)]; exact hg
      have hd1 : (4 : ℝ) ≤ (d + 1) ^ 2 :=
        calc (4 : ℝ) ≤ 3 ^ 2 := by norm_num
          _ ≤ (d + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (by positivity)]
      have hqs0 := hQs_nonneg x
      have hA2 : 0 ≤ (x ⬝ᵥ ur) ^ 2 / sr ^ 2 := by positivity
      calc ((sr - s) / s) ^ 2 * ((x ⬝ᵥ ur) ^ 2 / sr ^ 2)
          ≤ (1 / 2 ^ p) ^ 2 * (4 * (x ⬝ᵥ Qs *ᵥ x)) :=
            mul_le_mul hr2 (hu.trans hq) hA2 (by positivity)
        _ = (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) * 4 := by ring
        _ ≤ (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) * (d + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hd1 (by positivity)
    have hδ : ∀ x, (x ⬝ᵥ (δ1 + δ2)) ^ 2 ≤ (1 / 2 ^ p + β / 6) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      rw [dotProduct_add]
      exact sq_add_le_of_sq (by positivity) (by positivity) (hQs_nonneg x) (hε1 x) (hε2 x)
    have hsh := ell_shift (by positivity) h1 hδ
    intro x
    rw [hc2eq]
    have h2 := hsh x
    have hε : (1 + (1 / 2 ^ p + β / 6)) ^ 2 ≤ 1 + β :=
      eps_bound (by positivity) hβ0.le hβ1 hC
    have h3 := mul_le_mul_of_nonneg_right hε (hQs_nonneg x)
    have h4 := hQ2lo x
    exact h2.trans (h3.trans h4)

end SDPProof

-- ===== Sol_sdp_B.lean =====
namespace SDPProof
variable {k : ℕ} (C : ConjInstance k)

lemma yAt_cast (y : Slot C → ℚ) (p : Idx C.n C.M × Idx C.n C.M) :
    ((yAt y p : ℚ) : ℝ) = yAt (fun l => (y l : ℝ)) p := by
  unfold yAt; split_ifs <;> simp

lemma delta_cast (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    ((delta C y i j : ℚ) : ℝ) = delta C (fun l => (y l : ℝ)) i j := by
  rcases i with a | c <;> rcases j with b | c' <;> simp only [delta] <;> split_ifs <;>
    simp [yAt_cast]

lemma gramOf_cast (y : Slot C → ℚ) :
    ratToReal (gramOf C y) = gramOf C (fun l => (y l : ℝ)) := by
  ext i j; simp [ratToReal, gramOf, delta_cast]

lemma gramOf_eq_add (y : Slot C → ℝ) : gramOf C y = ratToReal (G0mat C) + delta C y := by
  ext i j; simp [gramOf, ratToReal]

lemma link_zero (c : Fin C.M) : link C c 0 = 1 := by simp [link]

lemma linked_zero (c : Fin C.M) : linked C c 0 = true := by simp [linked]

lemma link_var (c : Fin C.M) (j : Fin k) :
    link C c ((C.clause c).vars j).succ = sgnQ ((C.clause c).sign j) := by
  unfold link
  rw [if_neg (Fin.succ_ne_zero _), Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    rw [if_neg]
    intro h
    exact hj' ((C.clause c).vars_inj (Fin.succ_injective _ h))
  · simp

lemma linked_var (c : Fin C.M) (j : Fin k) : linked C c ((C.clause c).vars j).succ = true := by
  simp only [linked, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨j, rfl⟩

lemma sgnOf_eq (b : Bool) : sgnOf b = ((sgnQ b : ℚ) : ℝ) := by
  cases b <;> simp [sgnOf, sgnQ]

lemma G0_symm (hG0 : C.InAffine (ratToReal (G0mat C))) (i j : Idx C.n C.M) :
    (G0mat C j i : ℝ) = G0mat C i j := by
  have := congrFun (congrFun hG0.1 i) j
  simpa [ratToReal, Matrix.transpose_apply] using this

lemma delta_symm {K : Type} [Field K] (y : Slot C → K) (i j : Idx C.n C.M) :
    delta C y j i = delta C y i j := by
  rcases i with a | c <;> rcases j with b | c' <;> simp only [delta]
  · rcases lt_trichotomy a b with h | h | h
    · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos h]
    · subst h; simp
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]
  · rcases lt_trichotomy c c' with h | h | h
    · rw [if_neg (not_le.mpr h), if_pos h.le]
    · subst h; simp
    · rw [if_pos h.le, if_neg (not_le.mpr h)]

theorem gramOf_inAffine (hG0 : C.InAffine (ratToReal (G0mat C))) (y : Slot C → ℝ) :
    C.InAffine (gramOf C y) := by
  obtain ⟨hs, hd, hez, hdz⟩ := hG0
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, gramOf]
    rw [delta_symm C y i j]
    have := congrFun (congrFun hs i) j
    simp only [ratToReal, Matrix.transpose_apply, Matrix.map_apply] at this
    rw [this]
  · intro i
    have := hd i
    simp only [ratToReal, Matrix.map_apply] at this
    simp [gramOf, delta, this]
  · intro c
    have := hez c
    simp only [ratToReal, Matrix.map_apply, eIdx, zIdx] at this
    simp only [gramOf, eIdx, zIdx, delta, linked_zero, link_zero, if_true, le_refl, this]
    simp
  · intro c j
    have := hdz c j
    simp only [ratToReal, Matrix.map_apply, dIdx, zIdx] at this
    simp only [gramOf, dIdx, zIdx, delta, linked_var, link_var, if_true, le_refl, this, sgnOf_eq]
    ring

/-- The free coordinates of a real matrix (relative to `G₀`). -/
noncomputable def coord (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) : Slot C → ℝ :=
  fun l => G l.1.1 l.1.2 - (G0mat C l.1.1 l.1.2 : ℝ)

lemma yAt_coord (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (p : Idx C.n C.M × Idx C.n C.M)
    (hp : slotB C p = true) : yAt (coord C G) p = G p.1 p.2 - (G0mat C p.1 p.2 : ℝ) := by
  simp [yAt, hp, coord]

theorem gramOf_coord (hG0 : C.InAffine (ratToReal (G0mat C)))
    (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.InAffine G) : gramOf C (coord C G) = G := by
  obtain ⟨hs, hd, hez, hdz⟩ := hG
  obtain ⟨hs0, hd0, hez0, hdz0⟩ := hG0
  have hsG : ∀ i j, G j i = G i j := fun i j => by
    have := congrFun (congrFun hs i) j; simpa [Matrix.transpose_apply] using this
  have hs0' : ∀ i j, (G0mat C j i : ℝ) = G0mat C i j := fun i j => by
    have := congrFun (congrFun hs0 i) j; simpa [ratToReal, Matrix.transpose_apply] using this
  -- the shared–clause case
  have hsc : ∀ (a : Fin (C.n + 1)) (c : Fin C.M),
      (G0mat C (Sum.inl a) (Sum.inr c) : ℝ) + delta C (coord C G) (Sum.inl a) (Sum.inr c) =
        G (Sum.inl a) (Sum.inr c) := by
    intro a c
    simp only [delta]
    split_ifs with hl
    · rw [yAt_coord C G _ (by simp [slotB])]
      simp only
      simp only [linked, Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with h0 | ⟨j, hj⟩
      · subst h0
        have h1 := hez c; have h2 := hez0 c
        simp only [ratToReal, Matrix.map_apply, eIdx, zIdx] at h1 h2
        rw [link_zero, h1, h2]; push_cast; ring
      · subst hj
        have h1 := hdz c j; have h2 := hdz0 c j
        simp only [ratToReal, Matrix.map_apply, dIdx, zIdx] at h1 h2
        rw [link_var, h1, h2, sgnOf_eq]; ring
    · rw [yAt_coord C G _ (by simp [slotB, hl])]; ring
  ext i j
  rcases i with a | c <;> rcases j with b | c'
  · simp only [gramOf, delta]
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, yAt_coord C G _ (by simp [slotB, h])]; ring
    · subst h
      have := hd a; have h2 := hd0 a
      simp only [ratToReal, Matrix.map_apply] at h2
      simp [this, h2]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, yAt_coord C G _ (by simp [slotB, h])]
      simp only; rw [hsG, hs0']; ring
  · exact hsc a c'
  · show (G0mat C (Sum.inr c) (Sum.inl b) : ℝ) + delta C (coord C G) (Sum.inr c) (Sum.inl b) = _
    rw [delta_symm, hs0', hsG]; exact hsc b c
  · simp only [gramOf, delta]
    by_cases h : c ≤ c'
    · rw [if_pos h, yAt_coord C G _ (by simp [slotB, h])]; ring
    · rw [if_neg h, yAt_coord C G _ (by simp [slotB]; exact (not_le.mp h).le)]
      simp only; rw [hsG, hs0']; ring


lemma yAt_eq_sum {K : Type} [Field K] (y : Slot C → K) (p : Idx C.n C.M × Idx C.n C.M) :
    yAt y p = ∑ l, y l * yAt (Pi.single l (1 : K)) p := by
  unfold yAt
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

theorem delta_eq_sum {K : Type} [Field K] (y : Slot C → K) (i j : Idx C.n C.M) :
    delta C y i j = ∑ l, y l * delta C (Pi.single l (1 : K)) i j := by
  rcases i with a | c <;> rcases j with b | c' <;> simp only [delta] <;> split_ifs
  all_goals first
    | exact yAt_eq_sum C y _
    | simp
    | (rw [yAt_eq_sum C y, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring)

theorem quad_delta (y : Slot C → ℝ) (v : Idx C.n C.M → ℝ) :
    v ⬝ᵥ delta C y *ᵥ v = ∑ l, y l * (v ⬝ᵥ delta C (Pi.single l (1 : ℝ)) *ᵥ v) := by
  have hM : delta C y = ∑ l, y l • delta C (Pi.single l (1 : ℝ)) := by
    ext i j; rw [delta_eq_sum C y]; simp [Matrix.sum_apply]
  rw [hM, Matrix.sum_mulVec, dotProduct_sum]
  simp [smul_mulVec, dotProduct_smul]

lemma delta_single_cast (l : Slot C) (i j : Idx C.n C.M) :
    delta C (Pi.single l (1 : ℝ)) i j = ((delta C (Pi.single l (1 : ℚ)) i j : ℚ) : ℝ) := by
  rw [delta_cast]
  congr 1
  funext l'
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- The cut identity: `vᵀ G(y) v - vᵀ G(c) v = Σ_ℓ a_ℓ (y_ℓ - c_ℓ)` with `a = cutVec v`. -/
theorem quad_gramOf_sub (v : Idx C.n C.M → ℚ) (y c : Slot C → ℝ) :
    (fun i => (v i : ℝ)) ⬝ᵥ gramOf C y *ᵥ (fun i => (v i : ℝ)) -
      (fun i => (v i : ℝ)) ⬝ᵥ gramOf C c *ᵥ (fun i => (v i : ℝ)) =
      ∑ l, (cutVec C v l : ℝ) * (y l - c l) := by
  rw [gramOf_eq_add, gramOf_eq_add, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    quad_delta, quad_delta]
  simp only [add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (fun i => (v i : ℝ)) ⬝ᵥ delta C (Pi.single l (1 : ℝ)) *ᵥ (fun i => (v i : ℝ)) =
      (cutVec C v l : ℝ) := by
    simp only [cutVec, dotProduct, mulVec, delta_single_cast]
    push_cast; rfl
  rw [this]; ring


/-- The clause-diagonal free coordinate `q_C`. -/
def diagSlot (c : Fin C.M) : Slot C := ⟨(Sum.inr c, Sum.inr c), by simp [slotB]⟩

lemma objVec_eq_sum (l : Slot C) : (objVec C l : ℝ) = ∑ c, if l = diagSlot C c then (C.w c : ℝ) else 0 := by
  obtain ⟨⟨p, q⟩, h⟩ := l
  rcases p with a | c1 <;> rcases q with b | c2
  · simp [objVec, diagSlot]
  · simp [objVec, diagSlot]
  · simp [slotB] at h
  · simp only [objVec, diagSlot, Subtype.mk.injEq, Prod.mk.injEq, Sum.inr.injEq]
    by_cases hc : c1 = c2
    · subst hc; simp [eq_comm]
    · rw [if_neg hc]; push_cast
      symm; apply Finset.sum_eq_zero; intro c _
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hc rfl

theorem objective_gramOf (y : Slot C → ℝ) :
    C.objective (gramOf C y) = C.objective (ratToReal (G0mat C)) + ∑ l, (objVec C l : ℝ) * y l := by
  simp only [ConjInstance.objective, gramOf, zIdx, ratToReal, Matrix.map_apply]
  simp only [delta, le_refl, if_true, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [objVec_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [yAt, diagSlot, slotB]

theorem objective_cast (y : Slot C → ℚ) :
    C.objective (ratToReal (gramOf C y)) = (objQ C y : ℝ) := by
  simp [ConjInstance.objective, objQ, ratToReal]

lemma two_point {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {p q : ι} (hpq : p ≠ q) (a b : ℝ) :
    0 ≤ a * a * A p p + a * b * (A p q + A q p) + b * b * A q q := by
  have h := hA.dotProduct_mulVec_nonneg (Pi.single p a + Pi.single q b)
  simp [Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add, add_dotProduct,
    single_dotProduct, Pi.single_apply, hpq, hpq.symm] at h
  linarith

lemma feasible_entry_le (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.Feasible G)
    (p q : Idx C.n C.M) : |G p q| ≤ 1 := by
  obtain ⟨⟨hsym, hdiag, hez, _⟩, hpsd⟩ := hG
  have hd : ∀ p, G p p ≤ 1 := by
    intro p
    rcases p with a | c
    · rw [hdiag]
    · have hq0 : 0 ≤ G (Sum.inr c) (Sum.inr c) := hpsd.diag_nonneg
      have h := two_point hpsd (p := eIdx) (q := zIdx c) (by simp [eIdx, zIdx])
        (-G (Sum.inr c) (Sum.inr c)) 1
      have h1 : G eIdx eIdx = 1 := hdiag 0
      have h2 : G eIdx (zIdx c) = G (Sum.inr c) (Sum.inr c) := hez c
      have h3 : G (zIdx c) eIdx = G (Sum.inr c) (Sum.inr c) := by rw [hsym.apply]; exact h2
      rw [h1, h2, h3] at h
      simp only [zIdx] at h
      nlinarith
  by_cases hpq : p = q
  · subst hpq
    rw [abs_le]
    exact ⟨by linarith [hpsd.diag_nonneg (i := p)], hd p⟩
  · have hs : G q p = G p q := hsym.apply p q
    have h1 := two_point hpsd hpq 1 1
    have h2 := two_point hpsd hpq 1 (-1)
    rw [hs] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [hd p, hd q]

theorem objective_le_one (hC : C.Normalized) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ)
    (hG : C.Feasible G) : C.objective G ≤ 1 := by
  unfold ConjInstance.objective
  calc ∑ c, (C.w c : ℝ) * G (zIdx c) (zIdx c) ≤ ∑ c, (C.w c : ℝ) * 1 :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (le_trans (le_abs_self _) (feasible_entry_le C G hG _ _)) (by exact_mod_cast hC.1 c)
    _ = 1 := by simp only [mul_one]; exact_mod_cast hC.2

theorem objective_nonneg (hC : C.Normalized) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ)
    (hG : C.Feasible G) : 0 ≤ C.objective G := by
  unfold ConjInstance.objective
  exact Finset.sum_nonneg fun c _ => mul_nonneg (by exact_mod_cast hC.1 c) hG.2.diag_nonneg

theorem coord_bound (hG0 : C.Feasible (ratToReal (G0mat C)))
    (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.Feasible G) (l : Slot C) :
    |coord C G l| ≤ 2 := by
  unfold coord
  have h1 := feasible_entry_le C G hG l.1.1 l.1.2
  have h2 := feasible_entry_le C _ hG0 l.1.1 l.1.2
  simp only [ratToReal, Matrix.map_apply] at h2
  exact (abs_sub _ _).trans (by linarith)

lemma abs_link_le (hk : 1 ≤ k) (c : Fin C.M) (a : Fin (C.n + 1)) : |(link C c a : ℝ)| ≤ k := by
  unfold link
  split_ifs
  · simp; exact_mod_cast hk
  · push_cast
    calc |∑ j : Fin k, ((if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0 : ℚ) : ℝ)|
        ≤ ∑ j : Fin k, |((if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0 : ℚ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          split_ifs <;> simp [sgnQ] <;> split_ifs <;> simp
      _ = k := by simp

lemma abs_yAt_le (y : Slot C → ℝ) {s : ℝ} (hs : 0 ≤ s) (hy : ∀ l, |y l| ≤ s) (p) : |yAt y p| ≤ s := by
  unfold yAt; split_ifs
  · exact hy _
  · simpa using hs

lemma abs_delta_le (hk : 1 ≤ k) (y : Slot C → ℝ) {s : ℝ} (hs : 0 ≤ s) (hy : ∀ l, |y l| ≤ s)
    (i j : Idx C.n C.M) : |delta C y i j| ≤ k * s := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy' := abs_yAt_le C y hs hy
  have h1 : s ≤ k * s := by nlinarith
  rcases i with a | c <;> rcases j with b | c' <;> simp only [delta] <;> split_ifs <;>
    first
    | exact (hy' _).trans h1
    | (simp; positivity)
    | (rw [abs_mul]; exact mul_le_mul (abs_link_le C hk _ _) (hy' _) (abs_nonneg _) (by positivity))

/-- A coordinate box of half-width `s = λ/(2Dk)` around `G₀` lies in `𝓕`. -/
theorem box_feasible (hk : 1 ≤ k)
    (hinner : ∀ E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.InAffine (ratToReal (G0mat C) + E) →
      frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 → C.Feasible (ratToReal (G0mat C) + E))
    (hG0 : C.InAffine (ratToReal (G0mat C)))
    (y : Slot C → ℝ) (hy : ∀ l, |y l| ≤ (boxRad C : ℝ)) : C.Feasible (gramOf C y) := by
  rw [gramOf_eq_add]
  apply hinner
  · rw [← gramOf_eq_add]; exact gramOf_inAffine C hG0 y
  · have hD : (0 : ℝ) < gramDim C := by unfold gramDim; positivity
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlam : (0 : ℝ) < (lam C : ℝ) := by unfold lam; push_cast; positivity
    have hs : (0 : ℝ) ≤ (boxRad C : ℝ) := by unfold boxRad; push_cast; positivity
    have hb := abs_delta_le C hk y hs hy
    unfold frobNorm
    have hsum : ∑ i, ∑ j, delta C y i j ^ 2 ≤ ∑ _i : Idx C.n C.M, ∑ _j : Idx C.n C.M, ((k : ℝ) * boxRad C) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
    have hval : ∑ _i : Idx C.n C.M, ∑ _j : Idx C.n C.M, ((k : ℝ) * boxRad C) ^ 2 =
        (((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      unfold boxRad lam
      unfold gramDim at hD ⊢
      push_cast
      field_simp
    rw [hval] at hsum
    calc Real.sqrt _ ≤ Real.sqrt ((((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = _ := Real.sqrt_sq (by positivity)

end SDPProof

-- ===== T9.lean =====
namespace SDPProof
variable {k : ℕ} (C : ConjInstance k)

theorem coord_gramOf (y : Slot C → ℝ) : coord C (gramOf C y) = y := by
  funext l
  obtain ⟨⟨p, q⟩, h⟩ := l
  simp only [coord, gramOf, add_sub_cancel_left]
  rcases p with a | c <;> rcases q with b | c'
  · have hab : a < b := by simpa [slotB] using h
    simp [delta, hab, yAt, h]
  · have hl : linked C c' a = false := by simpa [slotB] using h
    simp [delta, hl, yAt, h]
  · simp [slotB] at h
  · have hc : c ≤ c' := by simpa [slotB] using h
    simp [delta, hc, yAt, h]

theorem delta_lin {K : Type} [Field K] (α β : K) (y z : Slot C → K) (i j : Idx C.n C.M) :
    delta C (fun l => α * y l + β * z l) i j = α * delta C y i j + β * delta C z i j := by
  rw [delta_eq_sum C (fun l => α * y l + β * z l), delta_eq_sum C y, delta_eq_sum C z,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem gramOf_comb (θ : ℝ) (y z : Slot C → ℝ) :
    gramOf C (fun l => (1 - θ) * y l + θ * z l) = (1 - θ) • gramOf C y + θ • gramOf C z := by
  ext i j
  simp only [gramOf, delta_lin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem feasible_comb (hG0 : C.InAffine (ratToReal (G0mat C))) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (y z : Slot C → ℝ) (hy : C.Feasible (gramOf C y)) (hz : C.Feasible (gramOf C z)) :
    C.Feasible (gramOf C (fun l => (1 - θ) * y l + θ * z l)) := by
  refine ⟨gramOf_inAffine C hG0 _, ?_⟩
  rw [gramOf_comb]
  exact (hy.2.smul (by linarith)).add (hz.2.smul h0)

lemma isSymm_gramOf_rat (hG0 : C.InAffine (ratToReal (G0mat C))) (y : Slot C → ℚ) :
    (gramOf C y).IsSymm := by
  have h := (gramOf_inAffine C hG0 (fun l => (y l : ℝ))).1
  rw [← gramOf_cast] at h
  ext i j
  have := congrFun (congrFun h i) j
  simp only [ratToReal, Matrix.transpose_apply, Matrix.map_apply] at this
  exact_mod_cast this

theorem gramWitness_none (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) (hG : G.IsSymm)
    (h : gramWitness C G = none) : (ratToReal G).PosSemidef := by
  set e := (finSumFinEquiv : Fin (C.n + 1) ⊕ Fin C.M ≃ Fin (C.n + 1 + C.M))
  have hn : psdWitness (C.n + 1 + C.M) (G.submatrix e.symm e.symm) = none := by
    simpa [gramWitness, e] using h
  have hs : (G.submatrix e.symm e.symm).IsSymm := by
    ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hG (e.symm i)) (e.symm j)
  have hq := psdWitness_none _ _ hs hn
  have hsym : (ratToReal G).IsSymm := by
    ext i j; simp only [ratToReal, Matrix.transpose_apply, Matrix.map_apply]
    rw [← Matrix.transpose_apply G i j, hG]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (ratToReal G)ᴴ = ratToReal G
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
  · have := hq (x ∘ e.symm)
    have e1 : (x ∘ e.symm) ⬝ᵥ (G.submatrix e.symm e.symm).map (fun q : ℚ => (q : ℝ)) *ᵥ (x ∘ e.symm) =
        x ⬝ᵥ ratToReal G *ᵥ x := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.submatrix_apply, Function.comp,
        ratToReal]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
    rw [e1] at this
    simpa using this

theorem gramWitness_some (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) (hG : G.IsSymm)
    (v : Idx C.n C.M → ℚ) (h : gramWitness C G = some v) : v ⬝ᵥ G *ᵥ v < 0 := by
  set e := (finSumFinEquiv : Fin (C.n + 1) ⊕ Fin C.M ≃ Fin (C.n + 1 + C.M))
  have hs : (G.submatrix e.symm e.symm).IsSymm := by
    ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hG (e.symm i)) (e.symm j)
  unfold gramWitness at h
  obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
  have := psdWitness_some _ _ hs v' hv'
  have e1 : v' ⬝ᵥ (G.submatrix e.symm e.symm) *ᵥ v' = (v' ∘ e) ⬝ᵥ G *ᵥ (v' ∘ e) := by
    simp only [dotProduct, mulVec, Matrix.submatrix_apply, Function.comp]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  rw [e1] at this; exact this


theorem prec_ok (N T t : ℕ) (hNpos : 1 ≤ N) (ht : t < T) {R2 : ℝ} (hR : 1 ≤ R2) :
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ≤ (1 / (12 * (N : ℝ) ^ 2)) * (R2 / 4 ^ t / 4) ∧
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ^ 2 ≤ ((1 / (12 * (N : ℝ) ^ 2)) / 6) ^ 2 * (R2 / 4 ^ t / 4) ∧
    (1 : ℝ) / 2 ^ (2 * T + 16 + 5 * N) ≤ (1 / (12 * (N : ℝ) ^ 2)) / 6 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h4T : (4 : ℝ) ^ (t + 1) ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) ht
  have hℓ : 1 / (4 : ℝ) ^ T ≤ R2 / 4 ^ t / 4 := by
    rw [div_div, ← pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) (t + 1)]
  have h22 : (2 : ℝ) ^ (2 * T + 16 + 5 * N) = 4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  have hpow : ∀ m : ℕ, (N : ℝ) ^ m ≤ (2 ^ N) ^ m := fun m => pow_le_pow_left₀ (by positivity) hN2 m
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hT : (0 : ℝ) < 4 ^ T := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) := by
          rw [h22]; ring
      _ ≤ (1 / (12 * (N : ℝ) ^ 2)) * (1 / 4 ^ T) := by
          rw [div_le_iff₀ (by positivity)]
          have h3 := hpow 3
          have : (12 : ℝ) * N ^ 3 ≤ 2 ^ 16 * (2 ^ N) ^ 5 := by
            have : ((2 : ℝ) ^ N) ^ 3 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
            nlinarith
          field_simp
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)
  · calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ^ 2 = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) ^ 2 := by
          rw [h22]; ring
      _ ≤ ((1 / (12 * (N : ℝ) ^ 2)) / 6) ^ 2 * (1 / 4 ^ T) := by
          rw [div_le_iff₀ (by positivity)]
          have h5 := hpow 5
          have h4T1 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
          have : (5184 : ℝ) * N ^ 5 ≤ (2 ^ 16 * (2 ^ N) ^ 5) ^ 2 := by
            have hx : (1 : ℝ) ≤ (2 ^ N) ^ 5 := one_le_pow₀ h2N
            have : ((2 : ℝ) ^ N) ^ 5 ≤ ((2 ^ N) ^ 5) ^ 2 := by nlinarith
            nlinarith
          field_simp
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)
  · rw [h22, show (1 / (12 * (N : ℝ) ^ 2)) / 6 = 1 / (72 * N ^ 2) by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have h2 := hpow 2
    have h4T1 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
    have : ((2 : ℝ) ^ N) ^ 2 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
    nlinarith


theorem gramOf_zero : gramOf C (0 : Slot C → ℚ) = G0mat C := by
  ext i j
  simp only [gramOf, Rat.cast_id]
  rw [delta_eq_sum]; simp

theorem objective_comb (θ : ℝ) (A B : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) :
    C.objective ((1 - θ) • A + θ • B) = (1 - θ) * C.objective A + θ * C.objective B := by
  simp only [ConjInstance.objective, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => by ring

theorem sq_sum_abs_ge {σ : Type} [Fintype σ] (x : σ → ℝ) : x ⬝ᵥ x ≤ (∑ i, |x i|) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  unfold dotProduct
  refine Finset.sum_le_sum fun i _ => ?_
  have : x i * x i = |x i| * |x i| := by rw [abs_mul_abs_self]
  rw [this]
  exact Finset.single_le_sum (f := fun j => |x i| * |x j|) (fun j _ => by positivity)
    (Finset.mem_univ i)

theorem box_quad {σ : Type} [Fintype σ] (y0 c : σ → ℝ) (Q : Matrix σ σ ℝ) {θ s0 : ℝ}
    (hs0 : 0 ≤ s0)
    (h : ∀ z : σ → ℝ, (∀ l, |z l| ≤ s0) → InEll c Q (fun l => (1 - θ) * y0 l + θ * z l)) :
    ∀ x, (θ * s0) ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x := by
  intro x
  set zp : σ → ℝ := fun l => if 0 ≤ x l then s0 else -s0
  have hzp : ∀ l, |zp l| ≤ s0 := fun l => by
    simp only [zp]; split_ifs <;> simp [abs_of_nonneg hs0]
  have hzm : ∀ l, |(-zp) l| ≤ s0 := fun l => by simpa using hzp l
  have h1 := h zp hzp x
  have h2 := h (-zp) hzm x
  have hxz : x ⬝ᵥ zp = s0 * ∑ i, |x i| := by
    unfold dotProduct; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zp]; split_ifs with hx
    · rw [abs_of_nonneg hx]; ring
    · rw [abs_of_neg (not_le.mp hx)]; ring
  set A := x ⬝ᵥ ((fun l => (1 - θ) * y0 l) - c)
  have e1 : x ⬝ᵥ ((fun l => (1 - θ) * y0 l + θ * zp l) - c) = A + θ * (x ⬝ᵥ zp) := by
    simp only [A, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have e2 : x ⬝ᵥ ((fun l => (1 - θ) * y0 l + θ * (-zp) l) - c) = A - θ * (x ⬝ᵥ zp) := by
    simp only [A, dotProduct, Pi.sub_apply, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at h1; rw [e2] at h2
  have hB : (θ * (x ⬝ᵥ zp)) ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by nlinarith
  rw [hxz] at hB
  have hs := sq_sum_abs_ge x
  calc (θ * s0) ^ 2 * (x ⬝ᵥ x) ≤ (θ * s0) ^ 2 * (∑ i, |x i|) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (θ * (s0 * ∑ i, |x i|)) ^ 2 := by ring
    _ ≤ _ := hB

theorem dim_ge_two (hk : 2 ≤ k) (hC : C.Normalized) : 2 ≤ dim C := by
  have hM : 0 < C.M := by
    rcases Nat.eq_zero_or_pos C.M with h | h
    · exfalso; have := hC.2; rw [Finset.sum_eq_zero (fun c _ => (Fin.elim0 (h ▸ c)))] at this
      norm_num at this
    · exact h
  have hn : k ≤ C.n := by
    have := Fintype.card_le_of_injective _ (C.clause ⟨0, hM⟩).vars_inj
    simpa using this
  have h1 : (1 : ℕ) < C.n + 1 := by omega
  have h2 : (2 : ℕ) < C.n + 1 := by omega
  let a : Slot C := ⟨(Sum.inl 0, Sum.inl ⟨1, h1⟩), by simp [slotB, Fin.lt_def]⟩
  let b : Slot C := ⟨(Sum.inl 0, Sum.inl ⟨2, h2⟩), by simp [slotB, Fin.lt_def]⟩
  have hab : a ≠ b := by
    intro h; have := congrArg (fun l : Slot C => l.1.2) h; simp [a, b] at this
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩


theorem step_none (p : ℕ) (st : State (Slot C)) (h : gramWitness C (gramOf C st.c) = none) :
    step C p st = ⟨(cutUpdate p st.c st.Q (objVec C)).1, (cutUpdate p st.c st.Q (objVec C)).2,
      if objQ C st.best < objQ C st.c then st.c else st.best⟩ := by
  simp [step, h]

theorem step_some (p : ℕ) (st : State (Slot C)) (v : Idx C.n C.M → ℚ)
    (h : gramWitness C (gramOf C st.c) = some v) :
    step C p st = ⟨(cutUpdate p st.c st.Q (cutVec C v)).1, (cutUpdate p st.c st.Q (cutVec C v)).2,
      st.best⟩ := by
  simp [step, h]

/-- Bookkeeping of the best point: it stays feasible and its objective never decreases, and a
feasible center is never better than the next best point. -/
theorem best_facts (hG0 : C.Feasible (ratToReal (G0mat C))) (p : ℕ) (st : State (Slot C))
    (hb : C.Feasible (ratToReal (gramOf C st.best))) :
    C.Feasible (ratToReal (gramOf C (step C p st).best)) ∧
    objQ C st.best ≤ objQ C (step C p st).best ∧
    (gramWitness C (gramOf C st.c) = none → objQ C st.c ≤ objQ C (step C p st).best) := by
  rcases hw : gramWitness C (gramOf C st.c) with _ | v
  · rw [step_none C p st hw]
    have hcf : C.Feasible (ratToReal (gramOf C st.c)) := by
      refine ⟨?_, gramWitness_none C _ (isSymm_gramOf_rat C hG0.1 st.c) hw⟩
      rw [gramOf_cast]; exact gramOf_inAffine C hG0.1 _
    simp only
    split_ifs with hlt
    · exact ⟨hcf, hlt.le, fun _ => le_rfl⟩
    · exact ⟨hb, le_rfl, fun _ => not_lt.mp hlt⟩
  · rw [step_some C p st v hw]
    exact ⟨hb, le_rfl, fun h => by cases h⟩


theorem solver_correct (hk : 5 ≤ k) (hC : C.Normalized) (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hG0 : C.Feasible (ratToReal (G0mat C)))
    (hinner : ∀ E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.InAffine (ratToReal (G0mat C) + E) →
      frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 → C.Feasible (ratToReal (G0mat C) + E)) :
    C.Feasible (ratToReal (sdpSolve C τ)) ∧
      C.sdpValue - τ ≤ C.objective (ratToReal (sdpSolve C τ)) := by
  set p := prec C τ with hp
  set T := iters C τ with hT
  set st : ℕ → State (Slot C) := fun t => (step C p)^[t] (initState C) with hst
  have hsucc : ∀ t, st (t + 1) = step C p (st t) := fun t => by
    simp only [hst]; rw [Function.iterate_succ_apply']
  have hsolve : sdpSolve C τ = gramOf C (st T).best := rfl
  set N := dim C with hN
  have hpN : p = 2 * T + 16 + 5 * N := rfl
  have hTK : T = (2 * N + 2) * (N * (Nat.log 2 ⌈volRatio C τ⌉₊ + 1)) := rfl
  have hst0 : st 0 = initState C := rfl
  clear_value st p T
  -- best point bookkeeping
  have hbest : ∀ t, C.Feasible (ratToReal (gramOf C (st t).best)) := by
    intro t
    induction t with
    | zero =>
      rw [hst0]; simp only [initState]
      rw [gramOf_zero]; exact hG0
    | succ t ih => rw [hsucc]; exact (best_facts C hG0 p (st t) ih).1
  have hmono : ∀ t, objQ C (st t).best ≤ objQ C (st (t + 1)).best := fun t => by
    rw [hsucc]; exact (best_facts C hG0 p (st t) (hbest t)).2.1
  have hchain : ∀ t, t ≤ T → objQ C (st t).best ≤ objQ C (st T).best := by
    intro t ht
    exact (monotone_nat_of_le_succ hmono) ht
  have hcen : ∀ t, gramWitness C (gramOf C (st t).c) = none →
      objQ C (st t).c ≤ objQ C (st (t + 1)).best := fun t h => by
    rw [hsucc]; exact (best_facts C hG0 p (st t) (hbest t)).2.2 h
  refine ⟨by rw [hsolve]; exact hbest T, ?_⟩
  rw [hsolve, objective_cast]
  by_contra hlt
  push_neg at hlt
  set fT : ℝ := (objQ C (st T).best : ℝ) with hfT
  have hk1 : 1 ≤ k := by omega
  have hN2 : 2 ≤ N := dim_ge_two C (by omega) hC
  -- a near-optimal feasible point
  have hne : (C.objective '' {G | C.Feasible G}).Nonempty := ⟨_, ⟨_, hG0, rfl⟩⟩
  have hbdd : BddAbove (C.objective '' {G | C.Feasible G}) := by
    refine ⟨1, ?_⟩; rintro _ ⟨G, hG, rfl⟩; exact objective_le_one C hC G hG
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hτr1 : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  obtain ⟨_, ⟨Gs, hGs, rfl⟩, hGsv⟩ :=
    exists_lt_of_lt_csSup hne (show C.sdpValue - τ / 2 < sSup (C.objective '' {G | C.Feasible G})
      by unfold ConjInstance.sdpValue; linarith)
  set ys := coord C Gs with hys
  have hgys : gramOf C ys = Gs := gramOf_coord C hG0.1 Gs hGs.1
  set θ : ℝ := τ / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by linarith
  set s0 : ℝ := (boxRad C : ℝ) with hs0
  have hs0pos : 0 < s0 := by
    rw [hs0]; unfold boxRad lam gramDim; push_cast
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  -- the set S
  set S : (Slot C → ℝ) → Prop := fun y => ∃ z : Slot C → ℝ, (∀ l, |z l| ≤ s0) ∧
    y = fun l => (1 - θ) * ys l + θ * z l with hS
  have hSfeas : ∀ y, S y → C.Feasible (gramOf C y) ∧ fT < C.objective (gramOf C y) := by
    rintro y ⟨z, hz, rfl⟩
    have hzf : C.Feasible (gramOf C z) := box_feasible C hk1 hinner hG0.1 z hz
    refine ⟨feasible_comb C hG0.1 hθ0.le hθ1 ys z (hgys ▸ hGs) hzf, ?_⟩
    rw [gramOf_comb, objective_comb, hgys]
    have h1 := objective_nonneg C hC _ hzf
    have h2 := objective_le_one C hC _ hGs
    have : 0 ≤ θ * C.objective (gramOf C z) := mul_nonneg hθ0.le h1
    nlinarith
  have hys_in : S (fun l => (1 - θ) * ys l) := ⟨0, fun l => by simp; exact hs0pos.le, by funext l; simp⟩
  have hcardN : Fintype.card (Slot C) = N := rfl
  have hDpos : (1 : ℝ) ≤ gramDim C := by unfold gramDim; push_cast; linarith [(C.n.cast_nonneg : (0:ℝ) ≤ C.n), (C.M.cast_nonneg : (0:ℝ) ≤ C.M)]
  set R2 : ℝ := (initRadSq C : ℝ) with hR2
  have hR2v : R2 = 4 * (gramDim C : ℝ) ^ 2 * N := by rw [hR2]; simp [initRadSq, hN]
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hR2ge : 4 * (N : ℝ) ≤ R2 := by
    rw [hR2v]; have : (1 : ℝ) ≤ (gramDim C : ℝ) ^ 2 := one_le_pow₀ hDpos
    nlinarith
  have hR21 : 1 ≤ R2 := by linarith
  set γ : ℝ := (2 * (N : ℝ) + 1) / (2 * N + 2) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hslack : (slack (Fintype.card (Slot C)) : ℝ) = 1 / (12 * (N : ℝ) ^ 2) := by
    rw [hcardN]; simp [slack]
  have hinv : ∀ t, t ≤ T → (st t).Qᵀ = (st t).Q ∧
      (∀ x, R2 / 4 ^ t * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (st t).Q *ᵥ x) ∧
      (castM (st t).Q).det ≤ γ ^ t * R2 ^ N ∧
      ∀ y, S y → InEll (castV (st t).c) (castM (st t).Q) y := by
    intro t
    induction t with
    | zero =>
      intro _
      have hQ0 : castM (st 0).Q = R2 • (1 : Matrix (Slot C) (Slot C) ℝ) := by
        ext i j
        simp only [hst0, initState, castM, Matrix.map_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [hR2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hst0, initState]
      · intro x; rw [hQ0]; simp [smul_mulVec, one_mulVec, dotProduct_smul]
      · rw [hQ0, det_smul, det_one, hcardN]; simp
      · rintro y hy x
        rw [hQ0]
        have hc0 : castV (st 0).c = 0 := by
          funext l; simp [hst0, initState, castV]
        rw [hc0, sub_zero]
        have hyf := (hSfeas y hy).1
        have hyb : ∀ l, |y l| ≤ 2 := by
          intro l
          have := coord_bound C hG0 _ hyf l
          rwa [coord_gramOf] at this
        have h1 := dot_sq_le_of_abs x y (by norm_num) hyb
        have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        have h1' : (x ⬝ᵥ y) ^ 2 ≤ 2 ^ 2 * ((N : ℝ) * (x ⬝ᵥ x)) := h1
        have h5 : 2 ^ 2 * ((N : ℝ) * (x ⬝ᵥ x)) ≤ R2 * (x ⬝ᵥ x) := by
          have := mul_le_mul_of_nonneg_right hR2ge hxx
          linarith
        linarith
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hℓ : 0 < R2 / 4 ^ t := by positivity
      obtain ⟨hA, hB, hC'⟩ := prec_ok N T t (by omega) (by omega) hR21
      rw [← hpN] at hA hB hC'
      rw [← hslack] at hA hB hC'
      have hR4 : R2 / 4 ^ t / 4 = R2 / 4 ^ (t + 1) := by rw [pow_succ]; ring
      -- generic conclusion from a cut with positive slack on S
      have finish : ∀ a : Slot C → ℚ, (∀ y, S y → 0 < castV a ⬝ᵥ (y - castV (st t).c)) →
          (cutUpdate p (st t).c (st t).Q a).2ᵀ = (cutUpdate p (st t).c (st t).Q a).2 ∧
          (∀ x, R2 / 4 ^ (t + 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (cutUpdate p (st t).c (st t).Q a).2 *ᵥ x) ∧
          (castM (cutUpdate p (st t).c (st t).Q a).2).det ≤ γ ^ (t + 1) * R2 ^ N ∧
          ∀ y, S y → InEll (castV (cutUpdate p (st t).c (st t).Q a).1)
            (castM (cutUpdate p (st t).c (st t).Q a).2) y := by
        intro a hpos
        have ha : a ≠ 0 := by
          intro h0
          have := hpos _ hys_in
          rw [h0] at this
          have hz : castV (0 : Slot C → ℚ) = 0 := by funext l; simp [castV]
          rw [hz, zero_dotProduct] at this
          exact lt_irrefl _ this
        obtain ⟨g1, g2, g3, g4⟩ := cut_step p (st t).c (st t).Q a (by rw [hcardN]; exact hN2) h1 hℓ
          h2 ha hA hB hC'
        refine ⟨g1, fun x => by rw [← hR4]; exact g2 x, ?_, fun y hy => g4 y (h4 y hy) (hpos y hy).le⟩
        rw [hcardN] at g3
        calc _ ≤ γ * (castM (st t).Q).det := g3
          _ ≤ γ * (γ ^ t * R2 ^ N) := mul_le_mul_of_nonneg_left h3 hγ0
          _ = γ ^ (t + 1) * R2 ^ N := by ring
      rcases hw : gramWitness C (gramOf C (st t).c) with _ | v
      · rw [hsucc, step_none C p (st t) hw]
        apply finish
        intro y hy
        have hyo := (hSfeas y hy).2
        have hc := hcen t hw
        have hc2 := hchain (t + 1) ht
        have e1 := objective_gramOf C y
        have e2 := objective_gramOf C (castV (st t).c)
        have e3 : C.objective (gramOf C (castV (st t).c)) = (objQ C (st t).c : ℝ) := by
          rw [← objective_cast, gramOf_cast]; rfl
        have e4 : castV (objVec C) ⬝ᵥ (y - castV (st t).c) =
            ∑ l, (objVec C l : ℝ) * y l - ∑ l, (objVec C l : ℝ) * castV (st t).c l := by
          simp only [dotProduct, castV, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [e4]
        have : (objQ C (st t).c : ℝ) ≤ fT := by
          rw [hfT]; exact_mod_cast hc.trans hc2
        linarith
      · rw [hsucc, step_some C p (st t) v hw]
        apply finish
        intro y hy
        have hyf := (hSfeas y hy).1
        have hneg := gramWitness_some C _ (isSymm_gramOf_rat C hG0.1 (st t).c) v hw
        have hq := quad_gramOf_sub C v y (castV (st t).c)
        have hpsd : 0 ≤ (fun i => (v i : ℝ)) ⬝ᵥ gramOf C y *ᵥ (fun i => (v i : ℝ)) := by
          have := hyf.2.dotProduct_mulVec_nonneg (fun i => (v i : ℝ))
          simpa using this
        have hcv : (fun i => (v i : ℝ)) ⬝ᵥ gramOf C (castV (st t).c) *ᵥ (fun i => (v i : ℝ)) =
            ((v ⬝ᵥ gramOf C (st t).c *ᵥ v : ℚ) : ℝ) := by
          have : gramOf C (castV (st t).c) = ratToReal (gramOf C (st t).c) := (gramOf_cast C _).symm
          rw [this]
          simp [ratToReal, dotProduct, mulVec]
        have hneg' : ((v ⬝ᵥ gramOf C (st t).c *ᵥ v : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
        have e4 : castV (cutVec C v) ⬝ᵥ (y - castV (st t).c) =
            ∑ l, (cutVec C v l : ℝ) * (y l - castV (st t).c l) := by
          simp only [dotProduct, castV, Pi.sub_apply]
        rw [e4, ← hq]
        linarith
  -- the final volume contradiction
  obtain ⟨h1, _, h3, h4⟩ := hinv T le_rfl
  have hq := box_quad ys (castV (st T).c) (castM (st T).Q) hs0pos.le
    (θ := θ) (fun z hz => h4 _ ⟨z, hz, rfl⟩)
  have hQTs : (castM (st T).Q)ᵀ = castM (st T).Q := by
    ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
    rw [← Matrix.transpose_apply (st T).Q i j, h1]
  have hdetlo := det_ge_of_ge_smul_one (castM (st T).Q) hQTs (by positivity) hq
  rw [hcardN] at hdetlo
  set L := Nat.log 2 ⌈volRatio C τ⌉₊ + 1 with hL
  set K := N * L with hK
  have hTK' : T = (2 * N + 2) * K := hTK
  have hγT : γ ^ T ≤ (1 / 2) ^ K := by
    rw [hTK', pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hγ0 _) (gamma_pow_le_half N) K
  set A : ℝ := (θ * s0) ^ 2 with hA
  have hApos : 0 < A := by positivity
  have hW : ((volRatio C τ : ℚ) : ℝ) = R2 / A := by
    rw [hA, hR2, hθ, hs0]; simp [volRatio]
  have hWlt : R2 / A < 2 ^ L := by
    rw [← hW]
    have h1 := Nat.le_ceil (volRatio C τ)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌈volRatio C τ⌉₊
    have h3 : ((volRatio C τ : ℚ) : ℝ) ≤ ((⌈volRatio C τ⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : ((⌈volRatio C τ⌉₊ : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hWN : (R2 / A) ^ N < (2 : ℝ) ^ K := by
    rw [hK, pow_mul']
    exact pow_lt_pow_left₀ hWlt (by positivity) (by omega)
  have hchain2 : A ^ N ≤ (1 / 2) ^ K * R2 ^ N :=
    hdetlo.trans (h3.trans (mul_le_mul_of_nonneg_right hγT (by positivity)))
  have : (2 : ℝ) ^ K ≤ (R2 / A) ^ N := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    calc (2 : ℝ) ^ K * A ^ N ≤ 2 ^ K * ((1 / 2) ^ K * R2 ^ N) := mul_le_mul_of_nonneg_left hchain2 h2K.le
      _ = R2 ^ N := by rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

end SDPProof

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
      C.Feasible (ratToReal (SDPSolver.sdpSolve C τ)) ∧
      C.sdpValue - τ ≤ C.objective (ratToReal (SDPSolver.sdpSolve C τ)) := by
  intro C hC τ hτ hτ1
  obtain ⟨_, hprops⟩ := lemma_7_1_G0_props k hk
  exact SDPProof.solver_correct C hk hC τ hτ hτ1 (hprops C).1 (hprops C).2.2.1
