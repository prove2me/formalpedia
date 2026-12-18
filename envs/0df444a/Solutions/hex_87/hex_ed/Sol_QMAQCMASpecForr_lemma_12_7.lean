-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_12_7
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T21:59:42.754495+00:00
-- url     : https://prove2.me/submissions/70e95241-9bb4-4ca8-b401-5605bcb3322b

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Lemma127Disproof

/-- The other point of `{0,1}^1`. -/
def one1 : Cube 1 := fun _ => true

lemma cube1_cases (x : Cube 1) : x = zeroC 1 ∨ x = one1 := by
  cases hx : x 0
  · left
    funext i
    fin_cases i
    simp [zeroC, hx]
  · right
    funext i
    fin_cases i
    simp [one1, hx]

lemma zero_ne_one1 : zeroC 1 ≠ one1 := by
  intro h
  have := congrFun h 0
  simp [zeroC, one1] at this

lemma univ_cube1 : (Finset.univ : Finset (Cube 1)) = {zeroC 1, one1} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cube1_cases x

lemma sum_cube1 (f : Cube 1 → ℕ) : ∑ x, f x = f (zeroC 1) + f one1 := by
  rw [univ_cube1, Finset.sum_pair zero_ne_one1]

/-- The depth `ℓ − u₀` (number of bosons outside the condensate). -/
def depth (u : Fock 1 22) : ℕ := 22 - occ u (zeroC 1)

lemma occ_zero_le (u : Fock 1 22) : occ u (zeroC 1) ≤ 22 := by
  have h := u.2
  have : ∑ x, ((u.1 x : ℕ)) = occ u (zeroC 1) + occ u one1 := sum_cube1 (fun x => (u.1 x : ℕ))
  unfold occ at *
  omega

lemma occ_one1 (u : Fock 1 22) : occ u one1 = depth u := by
  have h := u.2
  have : ∑ x, ((u.1 x : ℕ)) = occ u (zeroC 1) + occ u one1 := sum_cube1 (fun x => (u.1 x : ℕ))
  unfold depth
  unfold occ at *
  omega

lemma depth_le (u : Fock 1 22) : depth u ≤ 22 := by
  unfold depth
  omega

lemma eq_of_depth {u v : Fock 1 22} (h : depth u = depth v) : u = v := by
  have h0 : occ u (zeroC 1) = occ v (zeroC 1) := by
    have hu := occ_zero_le u
    have hv := occ_zero_le v
    unfold depth at h
    omega
  have h1 : occ u one1 = occ v one1 := by rw [occ_one1, occ_one1, h]
  apply Subtype.ext
  funext x
  rcases cube1_cases x with rfl | rfl
  · exact Fin.ext h0
  · exact Fin.ext h1

/-- The occupation tuple of depth `k`. -/
def mkF (k : ℕ) (hk : k ≤ 22) : Fock 1 22 :=
  ⟨fun x => if x = zeroC 1 then ⟨22 - k, by omega⟩ else ⟨k, by omega⟩, by
    show ∑ x, ((if x = zeroC 1 then (⟨22 - k, by omega⟩ : Fin 23) else ⟨k, by omega⟩ : Fin 23) : ℕ) = 22
    rw [sum_cube1 (fun x => ((if x = zeroC 1 then (⟨22 - k, by omega⟩ : Fin 23)
      else ⟨k, by omega⟩ : Fin 23) : ℕ))]
    simp only [if_true, if_neg zero_ne_one1.symm]
    omega⟩

lemma depth_mkF (k : ℕ) (hk : k ≤ 22) : depth (mkF k hk) = k := by
  unfold depth occ mkF
  simp only [if_true, Fin.val_mk]
  omega

/-- The counterexample: a weighted shift `W|k⟩ = (k + 2)|k + 2⟩` on depths. -/
noncomputable def Wc : Matrix (Fock 1 22) (Fock 1 22) ℂ :=
  fun u v => if depth u = depth v + 2 then ((depth v : ℂ) + 2) else 0

lemma con_iff (m : ℝ) (u : Fock 1 22) :
    ((22 : ℕ) : ℝ) - m ≤ (occ u (zeroC 1) : ℝ) ↔ (depth u : ℝ) ≤ m := by
  have h := occ_zero_le u
  unfold depth
  rw [Nat.cast_sub h]
  push_cast
  constructor <;> intro hh <;> linarith

lemma con_apply (m : ℝ) (u v : Fock 1 22) :
    QMAQCMASpecForr.Con (n := 1) (ℓ := 22) m u v = if u = v ∧ (depth u : ℝ) ≤ m then 1 else 0 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [if_true, true_and]
    by_cases hc : (depth u : ℝ) ≤ m
    · rw [if_pos ((con_iff m u).mpr hc), if_pos hc]
    · rw [if_neg (fun h' => hc ((con_iff m u).mp h')), if_neg hc]
  · simp [huv]

lemma mul_con_apply (M : Matrix (Fock 1 22) (Fock 1 22) ℂ) (m : ℝ) (u v : Fock 1 22) :
    (M * QMAQCMASpecForr.Con (n := 1) (ℓ := 22) m) u v = if (depth v : ℝ) ≤ m then M u v else 0 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.mul_diagonal]
  by_cases hc : (depth v : ℝ) ≤ m
  · rw [if_pos ((con_iff m v).mpr hc), if_pos hc, mul_one]
  · rw [if_neg (fun h' => hc ((con_iff m v).mp h')), if_neg hc, mul_zero]

lemma con_mul_apply (M : Matrix (Fock 1 22) (Fock 1 22) ℂ) (m : ℝ) (u v : Fock 1 22) :
    (QMAQCMASpecForr.Con (n := 1) (ℓ := 22) m * M) u v = if (depth u : ℝ) ≤ m then M u v else 0 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.diagonal_mul]
  by_cases hc : (depth u : ℝ) ≤ m
  · rw [if_pos ((con_iff m u).mpr hc), if_pos hc, one_mul]
  · rw [if_neg (fun h' => hc ((con_iff m u).mp h')), if_neg hc, zero_mul]


/-- Powers of the weighted shift. -/
lemma Wc_pow_apply (j : ℕ) (u v : Fock 1 22) :
    (Wc ^ j) u v = if depth u = depth v + 2 * j then
      ∏ i ∈ Finset.range j, ((depth v : ℂ) + 2 * i + 2) else 0 := by
  induction j generalizing u with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, mul_zero, add_zero, Finset.range_zero,
      Finset.prod_empty]
    by_cases h : u = v
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (eq_of_depth h'))]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    unfold Wc
    by_cases hv : depth v + 2 * j ≤ 22
    · rw [Finset.sum_eq_single (mkF (depth v + 2 * j) hv)]
      · rw [depth_mkF, if_pos rfl]
        by_cases hu : depth u = depth v + 2 * j + 2
        · rw [if_pos hu, if_pos (by omega)]
          rw [Finset.prod_range_succ]
          push_cast
          ring
        · rw [if_neg hu, if_neg (by omega), zero_mul]
      · intro t _ ht
        have : depth t ≠ depth v + 2 * j := by
          intro h
          apply ht
          apply eq_of_depth
          rw [h, depth_mkF]
        rw [if_neg this, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hu := depth_le u
      rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro t _
      have ht := depth_le t
      rw [if_neg (by omega : ¬ depth t = depth v + 2 * j), mul_zero]

lemma Wc_pow_eq_zero (j : ℕ) (hj : 12 ≤ j) : Wc ^ j = 0 := by
  ext u v
  rw [Wc_pow_apply, Matrix.zero_apply]
  have hu := depth_le u
  rw [if_neg (by omega)]

open scoped Matrix.Norms.L2Operator in
/-- A weighted partial permutation matrix has operator norm at most the largest weight. -/
lemma norm_le_of_partial {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (c : ℝ)
    (hc : 0 ≤ c)
    (hrow : ∀ u v v', A u v ≠ 0 → A u v' ≠ 0 → v = v')
    (hcol : ∀ u u' v, A u v ≠ 0 → A u' v ≠ 0 → u = u')
    (hb : ∀ u v, ‖A u v‖ ≤ c) : ‖A‖ ≤ c := by
  have hdiag : Aᴴ * A = Matrix.diagonal (fun v => ∑ u, star (A u v) * A u v) := by
    ext v v'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases hvv : v = v'
    · subst hvv
      rw [if_pos rfl]
    · rw [if_neg hvv]
      apply Finset.sum_eq_zero
      intro u _
      by_cases h1 : A u v = 0
      · rw [h1, star_zero, zero_mul]
      · by_cases h2 : A u v' = 0
        · rw [h2, mul_zero]
        · exact absurd (hrow u v v' h1 h2) hvv
  have hent : ∀ v, ‖∑ u, star (A u v) * A u v‖ ≤ c ^ 2 := by
    intro v
    by_cases hex : ∃ u, A u v ≠ 0
    · obtain ⟨u₀, hu₀⟩ := hex
      rw [Finset.sum_eq_single u₀]
      · rw [norm_mul, norm_star, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb u₀ v) 2
      · intro u _ hu
        have : A u v = 0 := by
          by_contra h
          exact hu (hcol u u₀ v h hu₀)
        rw [this, star_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · push Not at hex
      rw [Finset.sum_eq_zero (fun u _ => by rw [hex u, star_zero, zero_mul]), norm_zero]
      positivity
  have hD : ‖Aᴴ * A‖ ≤ c ^ 2 := by
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hent
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hD
  nlinarith [norm_nonneg A]

lemma Wc_ne_zero {u v : Fock 1 22} (h : Wc u v ≠ 0) : depth u = depth v + 2 := by
  unfold Wc at h
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

open scoped Matrix.Norms.L2Operator in
/-- The weighted shift satisfies (125a)–(125b) with `M = 1`. -/
lemma pred_Wc : Pred127 1 Wc := by
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · -- the norm bound
    rw [show (1 : ℝ) * m = m by ring]
    show ‖QMAQCMASpecForr.Con (n := 1) (ℓ := 22) (m : ℝ) * Wc * QMAQCMASpecForr.Con (m : ℝ)‖ ≤ m
    have hA : ∀ u v, (QMAQCMASpecForr.Con (n := 1) (ℓ := 22) (m : ℝ) * Wc *
        QMAQCMASpecForr.Con (n := 1) (ℓ := 22) (m : ℝ)) u v =
        if (depth v : ℝ) ≤ m ∧ (depth u : ℝ) ≤ m then Wc u v else 0 := by
      intro u v
      rw [mul_con_apply, con_mul_apply]
      by_cases h1 : (depth v : ℝ) ≤ m <;> by_cases h2 : (depth u : ℝ) ≤ m <;> simp [h1, h2]
    apply norm_le_of_partial _ _ (Nat.cast_nonneg m)
    · intro u v v' h1 h2
      rw [hA] at h1 h2
      have e1 : Wc u v ≠ 0 := by
        intro h
        apply h1
        split_ifs <;> simp [h]
      have e2 : Wc u v' ≠ 0 := by
        intro h
        apply h2
        split_ifs <;> simp [h]
      have := Wc_ne_zero e1
      have := Wc_ne_zero e2
      exact eq_of_depth (by omega)
    · intro u u' v h1 h2
      rw [hA] at h1 h2
      have e1 : Wc u v ≠ 0 := by
        intro h
        apply h1
        split_ifs <;> simp [h]
      have e2 : Wc u' v ≠ 0 := by
        intro h
        apply h2
        split_ifs <;> simp [h]
      have := Wc_ne_zero e1
      have := Wc_ne_zero e2
      exact eq_of_depth (by omega)
    · intro u v
      rw [hA]
      split_ifs with h
      · unfold Wc
        split_ifs with h'
        · have : ((depth v : ℂ) + 2) = (((depth v + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [← h']
          exact h.2
        · simp
      · simp
  · -- `W Con_m = Con_{m+2} W Con_m`
    ext u v
    rw [mul_con_apply, mul_con_apply, con_mul_apply]
    by_cases hv : (depth v : ℝ) ≤ m
    · rw [if_pos hv, if_pos hv]
      by_cases hW : Wc u v = 0
      · rw [hW]
        simp
      · have := Wc_ne_zero hW
        have hu : (depth u : ℝ) ≤ (m : ℝ) + 2 := by
          rw [this]
          push_cast
          linarith
        rw [if_pos hu]
    · rw [if_neg hv, if_neg hv]
  · -- `Con_{m+2} W Con_m = Con_{m+2} W Con_{m+2} Con_m`
    rw [Matrix.mul_assoc (QMAQCMASpecForr.Con ((m : ℝ) + 2) * Wc)]
    congr 1
    ext u v
    rw [con_mul_apply, con_apply]
    by_cases huv : u = v
    · subst huv
      by_cases h : (depth u : ℝ) ≤ m
      · have h2 : (depth u : ℝ) ≤ (m : ℝ) + 2 := by linarith
        simp [h, h2]
      · simp [h]
    · simp [huv]


open scoped Matrix.Norms.L2Operator in
lemma opNorm_eq' {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (A : Matrix m k ℂ) :
    QMAQCMASpecForr.opNorm A = ‖A‖ := rfl

open scoped Matrix.Norms.L2Operator in
lemma entry_le_norm {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq m]
    (A : Matrix m k ℂ) (i : m) (j : k) : ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv m ℂ).symm (A *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp [EuclideanSpace.single_apply]

lemma X_pow_apply (j : ℕ) (u v : Fock 1 22) :
    ((-(1 / (3 : ℝ)) • Wc) ^ j) u v = ((-(1 / (3 : ℝ))) ^ j : ℝ) • (Wc ^ j) u v := by
  rw [smul_pow, Matrix.smul_apply]

lemma taylor_apply (X : Matrix (Fock 1 22) (Fock 1 22) ℂ) (d : ℕ) (u v : Fock 1 22) :
    (polyOp (taylorPoly d) X) u v =
      ∑ j ∈ Finset.range (d + 1), (1 / (j.factorial : ℝ)) • (X ^ j) u v := by
  unfold polyOp taylorPoly
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply]

lemma exp_apply (u v : Fock 1 22) :
    (NormedSpace.exp (-(1 / (3 : ℝ)) • Wc)) u v =
      ∑ j ∈ Finset.range 12, ((j.factorial : ℂ)⁻¹) * ((-(1 / (3 : ℝ)) • Wc) ^ j) u v := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp only
  rw [tsum_eq_sum (s := Finset.range 12)]
  · rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_apply, smul_eq_mul]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [smul_pow, Wc_pow_eq_zero j hj, smul_zero, smul_zero]

end Lemma127Disproof

open Lemma127Disproof

/-- **Lemma 12.7 is false as stated.** -/
theorem solution : ¬ (∀ (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (M : ℝ) (hM : 0 < M) (hW : Pred127 M W) (r : ℕ) (s : ℝ) (hs : 3 * M ≤ s) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ Real.exp (-1)) (d : ℕ) (hd : 4 * Real.log (1 / ε) + r ≤ d),
    opNorm ((polyOp (taylorPoly d) (-(1 / s) • W) - NormedSpace.exp (-(1 / s) • W)) *
      Con (r : ℝ)) ≤ ε) := by
  intro h
  have hlog : Real.log (1 / Real.exp (-1)) = 1 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have key := h 1 22 le_rfl (by norm_num) Wc 1 one_pos pred_Wc 4 3 (by norm_num) (Real.exp (-1))
    (Real.exp_pos _) le_rfl 8 (by rw [hlog]; norm_num)
  set u := mkF 22 le_rfl with hu
  set v := mkF 4 (by norm_num) with hv
  have hdu : depth u = 22 := depth_mkF 22 le_rfl
  have hdv : depth v = 4 := depth_mkF 4 (by norm_num)
  have hent := entry_le_norm ((polyOp (taylorPoly 8) (-(1 / (3 : ℝ)) • Wc) -
    NormedSpace.exp (-(1 / (3 : ℝ)) • Wc)) * QMAQCMASpecForr.Con (n := 1) (ℓ := 22) ((4 : ℕ) : ℝ)) u v
  have hval : ((polyOp (taylorPoly 8) (-(1 / (3 : ℝ)) • Wc) -
      NormedSpace.exp (-(1 / (3 : ℝ)) • Wc)) * QMAQCMASpecForr.Con (n := 1) (ℓ := 22) ((4 : ℕ) : ℝ))
        u v = ((10218700800 / (362880 * 19683) : ℝ) : ℂ) := by
    rw [mul_con_apply, if_pos (by rw [hdv]), Matrix.sub_apply, taylor_apply, exp_apply]
    simp only [X_pow_apply, Wc_pow_apply, hdu, hdv]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Finset.prod_range_succ, Nat.factorial]
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hent
  have h1 : (1 : ℝ) ≤ 10218700800 / (362880 * 19683) := by norm_num
  have h2 := Real.exp_neg_one_lt_d9
  rw [opNorm_eq'] at key
  linarith
