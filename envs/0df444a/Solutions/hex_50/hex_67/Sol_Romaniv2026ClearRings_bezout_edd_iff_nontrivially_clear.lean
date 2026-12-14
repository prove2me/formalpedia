-- Prove2me | solution 1 for Romaniv2026ClearRings.bezout_edd_iff_nontrivially_clear
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:35:59.616556+00:00
-- url     : https://prove2.me/submissions/c6298b54-c5ba-402e-a802-f531dc0226e7

import Theorems.hex_5a.hex_e3.Thm_Romaniv2026ClearRings_nontrivially_clear_iff_full

/-!
O. Romaniv, arXiv:2612.09557v1, Theorem 3.1.
The reverse implication is proved here via the primitive row criterion,
including the passage from two rows to arbitrary rectangular matrices.
-/
open Matrix Romaniv2026ClearRings

namespace BezoutReduction

variable {R : Type} [CommRing R] [IsDomain R] [IsBezout R]

private def Criterion (R : Type) [CommRing R] :=
  ∀ A : Matrix (Fin 2) (Fin 2) R, IsFull A → A.det ≠ 0 → IsNontriviallyClear A

/-- Split off a common factor, leaving a primitive pair, also for the zero pair. -/
private lemma factor (a b : R) :
    ∃ g x y : R, a = g * x ∧ b = g * y ∧ IsCoprime x y := by
  obtain ⟨x, hx⟩ := IsBezout.gcd_dvd_left a b
  obtain ⟨y, hy⟩ := IsBezout.gcd_dvd_right a b
  by_cases h : IsBezout.gcd a b = 0
  · rw [h, zero_mul] at hx hy
    exact ⟨0, 1, 0, by simp [hx], by simp [hy], ⟨1, 0, by simp⟩⟩
  obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum a b
  refine ⟨_, x, y, hx, hy, u, v, mul_left_cancel₀ h ?_⟩
  calc
    _ = u * a + v * b := by
      linear_combination -u * hx - v * hy
    _ = _ := by rw [huv, mul_one]

/-- Every singular two by two matrix admits a primitive left null row. -/
private lemma null_row (M : Matrix (Fin 2) (Fin 2) R) (h : M.det = 0) :
    ∃ p q : R, IsCoprime p q ∧ ∀ j, p * M 0 j + q * M 1 j = 0 := by
  by_cases hM : M = 0
  · exact ⟨1, 0, ⟨1, 0, by simp⟩, by simp [hM]⟩
  obtain ⟨j, hj⟩ : ∃ j, M 0 j ≠ 0 ∨ M 1 j ≠ 0 := by
    by_contra! h'
    apply hM
    ext i j
    fin_cases i
    · exact (h' j).1
    · exact (h' j).2
  obtain ⟨g, x, y, hx, hy, u, v, huv⟩ := factor (M 0 j) (M 1 j)
  have hg : g ≠ 0 := by
    intro hz
    simp [hz] at hx hy
    exact hj.elim (fun h => h hx) (fun h => h hy)
  refine ⟨y, -x, ⟨v, -u, by linear_combination huv⟩, fun k => ?_⟩
  apply mul_left_cancel₀ hg
  rw [mul_zero]
  calc
    _ = M 1 j * M 0 k - M 0 j * M 1 k := by rw [hx, hy]; ring
    _ = 0 := by
      rw [det_fin_two] at h
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;>
        rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;>
        first | ring1 | linear_combination h | linear_combination -h

/-- The nonunit summand is singular. Its primitive null row turns the sum
into a primitive row because the other summand is a unit. -/
private lemma primitive_row {A : Matrix (Fin 2) (Fin 2) R} (ha : IsNontriviallyClear A) :
    ∃ p q : R, IsCoprime p q ∧
      IsCoprime (p * A 0 0 + q * A 1 0) (p * A 0 1 + q * A 1 1) := by
  obtain ⟨M, U, ⟨V, _, hv⟩, _, hm, hu, rfl⟩ := ha
  have hdet : M.det = 0 := by
    by_contra hne
    have e := congrArg Matrix.det hv
    rw [det_mul, det_mul] at e
    have h1 : M.det * V.det = 1 := mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    exact hm ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, h1⟩))
  obtain ⟨p, q, hpq, h⟩ := null_row M hdet
  have he (j : Fin 2) :
      p * (M + U) 0 j + q * (M + U) 1 j = p * U 0 j + q * U 1 j := by
    simp only [Matrix.add_apply]
    linear_combination h j
  refine ⟨p, q, hpq, ?_⟩
  rw [he, he]
  apply IsRelPrime.isCoprime
  intro z h₀ h₁
  have hdu := (isUnit_iff_isUnit_det _).mp hu
  apply hpq.isRelPrime
  · rw [← hdu.dvd_mul_right, det_fin_two]
    convert dvd_sub (dvd_mul_of_dvd_left h₀ (U 1 1)) (dvd_mul_of_dvd_left h₁ (U 1 0)) using 1
    ring
  · rw [← hdu.dvd_mul_right, det_fin_two]
    convert dvd_sub (dvd_mul_of_dvd_left h₁ (U 0 0)) (dvd_mul_of_dvd_left h₀ (U 0 1)) using 1
    ring

omit [IsDomain R] [IsBezout R] in
private lemma full_triangle (a b c u v w : R) (h : u * a + v * b + w * c = 1) :
    IsFull (!![a, 0; b, c] : Matrix (Fin 2) (Fin 2) R) := by
  let A : Matrix (Fin 2) (Fin 2) R := !![a, 0; b, c]
  let J := TwoSidedIdeal.span ({A} : Set (Matrix (Fin 2) (Fin 2) R))
  obtain ⟨I, hI⟩ := TwoSidedIdeal.equivMatrix.surjective J
  change I.matrix (Fin 2) = J at hI
  have ha : A ∈ I.matrix (Fin 2) := by
    rw [hI]
    exact TwoSidedIdeal.subset_span (Set.mem_singleton A)
  have he := (TwoSidedIdeal.mem_matrix _ I A).mp ha
  have hone : (1 : R) ∈ I := by
    rw [← h]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ _ (he 0 0))
      (I.mul_mem_left _ _ (he 1 0))) (I.mul_mem_left _ _ (he 1 1))
  have top : I = ⊤ := by
    apply top_unique
    exact fun x _ => by simpa using I.mul_mem_left x 1 hone
  change J = ⊤
  rw [← hI, top, TwoSidedIdeal.matrix_top]

/-- A primitive combination of the two rows retains all their common divisors. -/
private lemma triangle (h : Criterion R) (a b c : R) :
    ∃ p q : R, IsCoprime p q ∧
      ∀ z, z ∣ p * a + q * b → z ∣ q * c → z ∣ a ∧ z ∣ b ∧ z ∣ c := by
  by_cases ha : a = 0
  · exact ⟨0, 1, ⟨0, 1, by simp⟩, fun z hx hy =>
      ⟨by simp [ha], by simpa using hx, by simpa using hy⟩⟩
  obtain ⟨g, x, y, hx, hy, u, v, huv⟩ := factor a b
  by_cases hc : c = 0
  · refine ⟨u, v, ⟨x, y, by linear_combination huv⟩, fun z hz _ => ?_⟩
    have hg : u * a + v * b = g := by rw [hx, hy]; linear_combination g * huv
    rw [hg] at hz
    exact ⟨hz.trans ⟨x, hx⟩, hz.trans ⟨y, hy⟩, by simp [hc]⟩
  obtain ⟨d, e, f, he, hf, r, s, hrs⟩ := factor g c
  rw [he, mul_assoc] at hx hy
  have hfull := full_triangle (e * x) (e * y) f (r * u) (r * v) s
    (by linear_combination r * e * huv + hrs)
  have hdet : (!![e * x, 0; e * y, f] : Matrix (Fin 2) (Fin 2) R).det ≠ 0 := by
    have hex : e * x ≠ 0 := fun h' => ha (by rw [hx, h', mul_zero])
    have hfn : f ≠ 0 := fun h' => hc (by rw [hf, h', mul_zero])
    simpa [det_fin_two] using mul_ne_zero hex hfn
  obtain ⟨p, q, hpq, m, n, hmn⟩ := primitive_row (h _ hfull hdet)
  simp only [of_apply, cons_val_zero, cons_val_one, mul_zero, zero_add] at hmn
  refine ⟨p, q, hpq, fun z h₀ h₁ => ?_⟩
  have hd : z ∣ d := by
    have deq : d = m * (p * a + q * b) + n * (q * c) := by
      rw [hx, hy, hf]
      linear_combination -d * hmn
    rw [deq]
    exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)
  exact ⟨hd.trans ⟨_, hx⟩, hd.trans ⟨_, hy⟩, hd.trans ⟨_, hf⟩⟩

omit [IsDomain R] in
private lemma content {ι : Type} [Fintype ι] (x : ι → R) :
    ∃ w : ι → R, ∀ i, (∑ j, w j * x j) ∣ x i := by
  let I := Ideal.span (Set.range x)
  let : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.finite_range x))
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show Submodule.IsPrincipal.generator I ∈ Ideal.span (Set.range x)
      from Submodule.IsPrincipal.generator_mem I)
  refine ⟨w, fun i => ?_⟩
  rw [hw]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i, rfl⟩)

/-- Replace two rows by one without losing any common-divisor information.
The column span of the two-row matrix has generators (a,b) and (0,c). -/
private lemma combine {ι : Type} [Fintype ι] (h : Criterion R) (x y : ι → R) :
    ∃ p q : R, IsCoprime p q ∧ ∀ z, (∀ j, z ∣ p * x j + q * y j) →
      ∀ j, z ∣ x j ∧ z ∣ y j := by
  obtain ⟨w, hw⟩ := content x
  let a := ∑ j, w j * x j
  let b := ∑ j, w j * y j
  choose t ht using hw
  let r := fun j => y j - t j * b
  obtain ⟨v, hv⟩ := content r
  let c := ∑ j, v j * r j
  obtain ⟨p, q, hpq, hdiv⟩ := triangle h a b c
  refine ⟨p, q, hpq, fun z hz i => ?_⟩
  have h₁ : z ∣ p * a + q * b := by
    have e : p * a + q * b = ∑ j, w j * (p * x j + q * y j) := by
      simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hz j) _
  have h₂ : z ∣ q * c := by
    unfold c
    rw [Finset.mul_sum]
    apply Finset.dvd_sum
    intro j _
    rw [mul_left_comm]
    apply dvd_mul_of_dvd_right
    have e : q * r j = (p * x j + q * y j) - t j * (p * a + q * b) := by
      have htj : x j = a * t j := ht j
      simp only [r, htj]
      ring
    rw [e]
    exact dvd_sub (hz j) (dvd_mul_of_dvd_right h₁ _)
  obtain ⟨ha, hb, hc⟩ := hdiv z h₁ h₂
  refine ⟨ha.trans ⟨t i, ht i⟩, ?_⟩
  have hi := dvd_add (hc.trans (hv i)) (dvd_mul_of_dvd_right hb (t i))
  simpa [r] using hi

section Operations

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Put a determinant-one two by two matrix in rows and columns i,j. -/
private def op (i j : ι) (p q r s : R) : Matrix ι ι R :=
  Matrix.of fun k => if k = i then Pi.single i p + Pi.single j q
    else if k = j then Pi.single i r + Pi.single j s else Pi.single k 1

omit [IsDomain R] [IsBezout R] in
private lemma op_mul (A : Matrix ι κ R) (i j : ι) (p q r s : R) (k : ι) (l : κ) :
    (op i j p q r s * A) k l =
      if k = i then p * A i l + q * A j l
      else if k = j then r * A i l + s * A j l else A k l := by
  rw [Matrix.mul_apply']
  change (if k = i then Pi.single i p + Pi.single j q
    else if k = j then Pi.single i r + Pi.single j s else Pi.single k 1) ⬝ᵥ
      (fun a => A a l) = _
  split_ifs <;> simp only [add_dotProduct, single_dotProduct, one_mul]

omit [IsDomain R] [IsBezout R] in
private lemma op_unit {i j : ι} (hij : j ≠ i) {p q r s : R} (h : p * s - q * r = 1) :
    IsUnit (op i j p q r s) := by
  refine isUnit_iff_exists_inv.mpr ⟨op i j s (-q) (-r) p, ?_⟩
  ext k l
  rw [op_mul]
  simp only [op, Matrix.of_apply, ite_true, if_neg hij, Pi.add_apply, Pi.single_apply,
    Matrix.one_apply]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [hij.symm]
      linear_combination h
    · by_cases hj : l = j
      · subst l
        simp [hij, hij.symm]
        ring
      · simp [hl, hj, Ne.symm hl]
  · by_cases hj : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simp [hij, hij.symm]
        ring
      · by_cases hl' : l = j
        · subst l
          simp [hij]
          linear_combination h
        · simp [hl, hl', Ne.symm hl', hij]
    · simp [hk, hj, Pi.single_apply, eq_comm]

/-- Make the first row detect every common divisor of the matrix. -/
private lemma top_row (h : Criterion R) (A : Matrix ι κ R) [Fintype κ] (i : ι) :
    ∃ P : Matrix ι ι R, IsUnit P ∧ ∀ z, (∀ l, z ∣ (P * A) i l) →
      ∀ k l, z ∣ (P * A) k l := by
  suffices hh : ∀ F : Finset ι, ∃ P : Matrix ι ι R, IsUnit P ∧
      ∀ z, (∀ l, z ∣ (P * A) i l) → ∀ k ∈ F, ∀ l, z ∣ (P * A) k l by
    obtain ⟨P, hp, hd⟩ := hh Finset.univ
    exact ⟨P, hp, fun z hz k => hd z hz k (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨1, isUnit_one, by simp⟩
  | @insert j F _ ih =>
    obtain ⟨P, hp, hd⟩ := ih
    by_cases hj : j = i
    · subst j
      refine ⟨P, hp, fun z hz k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hz
      · exact hd z hz k hk
    obtain ⟨p, q, ⟨u, v, huv⟩, hc⟩ := combine h ((P * A) i) ((P * A) j)
    let T := op i j p q (-v) u
    have hu : IsUnit T := op_unit hj (by linear_combination huv)
    refine ⟨T * P, hu.mul hp, fun z hz k hk l => ?_⟩
    simp only [T, Matrix.mul_assoc, op_mul, ite_true] at hz ⊢
    have hw := hc z hz
    split_ifs with hki hkj
    · exact hz l
    · exact dvd_add (dvd_mul_of_dvd_right (hw l).1 _) (dvd_mul_of_dvd_right (hw l).2 _)
    · exact hd z (fun a => (hw a).1) k ((Finset.mem_insert.mp hk).resolve_left hkj) l

/-- Bézout elimination on a chosen column. With a dividing pivot already
in place we can insist that the distinguished row stays fixed. -/
private lemma clear_column (A : Matrix ι κ R) (i : ι) (l : κ)
    (keep : Prop) (hkeep : keep → ∀ k, A i l ∣ A k l) :
    ∃ P : Matrix ι ι R, IsUnit P ∧ (keep → ∀ a, (P * A) i a = A i a) ∧
      ∀ k, k ≠ i → (P * A) k l = 0 := by
  classical
  suffices hh : ∀ F : Finset ι, ∃ P : Matrix ι ι R, IsUnit P ∧
      (keep → ∀ a, (P * A) i a = A i a) ∧ ∀ k ∈ F, k ≠ i → (P * A) k l = 0 by
    obtain ⟨P, hp, he, hz⟩ := hh Finset.univ
    exact ⟨P, hp, he, fun k => hz k (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨1, isUnit_one, by simp⟩
  | @insert j F _ ih =>
    obtain ⟨P, hp, he, hz⟩ := ih
    by_cases hj : j = i
    · subst j
      exact ⟨P, hp, he, fun k hk hki => hz k ((Finset.mem_insert.mp hk).resolve_left hki) hki⟩
    obtain ⟨p, q, r, s, hdet, hkill, hfix⟩ :
        ∃ p q r s : R, p * s - q * r = 1 ∧
          r * (P * A) i l + s * (P * A) j l = 0 ∧ (keep → p = 1 ∧ q = 0) := by
      by_cases h : keep
      · have hd : (P * A) i l ∣ (P * A) j l := by
          rw [he h, Matrix.mul_apply]
          exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hkeep h k) _
        obtain ⟨t, ht⟩ := hd
        exact ⟨1, 0, -t, 1, by simp, by rw [ht]; ring, fun _ => ⟨rfl, rfl⟩⟩
      · obtain ⟨g, x, y, hx, hy, u, v, huv⟩ := factor ((P * A) i l) ((P * A) j l)
        exact ⟨u, v, -y, x, by linear_combination huv, by rw [hx, hy]; ring, by tauto⟩
    refine ⟨op i j p q r s * P, (op_unit hj hdet).mul hp, ?_, ?_⟩
    · intro h a
      simp [Matrix.mul_assoc, op_mul, (hfix h).1, (hfix h).2, he h]
    · intro k hk hki
      rw [Matrix.mul_assoc, op_mul, if_neg hki]
      split_ifs with hkj
      · exact hkill
      · exact hz k ((Finset.mem_insert.mp hk).resolve_left hkj) hki

end Operations

section Blocks

variable {m n k : ℕ}

private def block (a : R) (B : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
    (fun u => Fin.cases 0 (B u) j) i

omit [IsDomain R] [IsBezout R] in
private lemma block_mul (a b : R) (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin n) R) :
    block a A * block b B = block (a * b) (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ]

omit [IsDomain R] [IsBezout R] in
private lemma block_unit {P : Matrix (Fin m) (Fin m) R} (hp : IsUnit P) :
    IsUnit (block 1 P) := by
  obtain ⟨Q, hq⟩ := hp.exists_right_inv
  refine isUnit_iff_exists_inv.mpr ⟨block 1 Q, ?_⟩
  rw [block_mul, one_mul, hq]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block, Matrix.one_apply]
  intro he
  exact (Fin.succ_ne_zero _ he.symm).elim

omit [IsDomain R] [IsBezout R] in
private lemma dvd_right {ι κ μ : Type} [Fintype κ] {z : R} {A : Matrix ι κ R}
    (B : Matrix κ μ R) {i : ι} (h : ∀ j, z ∣ A i j) (l : μ) : z ∣ (A * B) i l := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h j) _

omit [IsDomain R] [IsBezout R] in
private lemma dvd_left {ι κ μ : Type} [Fintype κ] {z : R} {B : Matrix κ μ R}
    (A : Matrix ι κ R) {l : μ} (h : ∀ j, z ∣ B j l) (i : ι) : z ∣ (A * B) i l := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

/-- Split off one diagonal entry dividing the remaining submatrix. -/
private lemma pivot (h : Criterion R) (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) :
    ∃ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
      (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a : R) (B : Matrix (Fin m) (Fin n) R),
      IsUnit P ∧ IsUnit Q ∧ P * A * Q = block a B ∧ ∀ i j, a ∣ B i j := by
  obtain ⟨P, hp, htop⟩ := top_row h A 0
  obtain ⟨T, ht, _, hz⟩ := clear_column (P * A)ᵀ 0 0 False (by simp)
  let Q := Tᵀ
  let C := P * A * Q
  let a := C 0 0
  have hq : IsUnit Q := (Matrix.isUnit_transpose _).mpr ht
  have hrow (j) (hj : j ≠ 0) : C 0 j = 0 := by
    change (P * A * Tᵀ)ᵀ j 0 = 0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hz j hj
  have hd : ∀ i j, a ∣ C i j := by
    have hc : ∀ j, a ∣ C 0 j := by
      intro j
      by_cases hj : j = 0
      · subst j; exact dvd_refl _
      · rw [hrow j hj]; exact dvd_zero _
    obtain ⟨U, hu⟩ := hq.exists_right_inv
    have hh : ∀ j, a ∣ (P * A) 0 j := by
      simpa only [C, Matrix.mul_assoc (P * A), hu, Matrix.mul_one] using dvd_right U hc
    exact fun i => dvd_right Q (htop a hh i)
  obtain ⟨V, hv, hfix, hcol⟩ := clear_column C 0 0 True (fun _ i => hd i 0)
  refine ⟨V * P, Q, a, (V * C).submatrix Fin.succ Fin.succ, hv.mul hp, hq, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P A]
    change V * C = _
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [hfix trivial]
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact hrow j.succ (Fin.succ_ne_zero _)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hcol i.succ (Fin.succ_ne_zero _)
      | succ j => rfl
  · exact fun i j => dvd_left V (fun k => hd k j.succ) i.succ

end Blocks

private lemma reduction (h : Criterion R) : IsElementaryDivisorDomain R := by
  intro m
  induction m with
  | zero =>
    intro n A
    exact ⟨1, 1, isUnit_one, isUnit_one, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro n A
    cases n with
    | zero =>
      exact ⟨1, 1, isUnit_one, isUnit_one, fun _ j => Fin.elim0 j,
        fun _ _ i' => Fin.elim0 i'⟩
    | succ n =>
      obtain ⟨P, Q, a, B, hp, hq, he, hd⟩ := pivot h A
      obtain ⟨U, V, hu, hv, hoff, hchain⟩ := ih n B
      have hd' (i j) : a ∣ (U * B * V) i j :=
        dvd_right V (fun k => dvd_left U (fun l => hd l k) i) j
      refine ⟨block 1 U * P, Q * block 1 V, (block_unit hu).mul hp,
        hq.mul (block_unit hv), ?_⟩
      have e : block 1 U * P * A * (Q * block 1 V) = block a (U * B * V) := by
        rw [← Matrix.mul_assoc _ Q, Matrix.mul_assoc _ P, Matrix.mul_assoc _ (P * A) Q, he,
          block_mul, block_mul, one_mul, mul_one]
      rw [e]
      constructor
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · rfl
        · rfl
        · exact hoff _ _ (by simpa using hij)
      · intro i j i' j' hi hj hij
        cases i using Fin.cases <;> cases i' using Fin.cases <;>
          cases j using Fin.cases <;> cases j' using Fin.cases <;>
          simp only [Fin.val_zero, Fin.val_succ] at hi hj hij <;> try omega
        · exact dvd_refl _
        · exact hd' _ _
        · rename_i i i₁ j j₁
          exact hchain i j i₁ j₁ (by omega) (by omega) (by omega)

end BezoutReduction

theorem solution (R : Type) [CommRing R] [IsDomain R] [IsBezout R] :
    IsElementaryDivisorDomain R ↔
      ∀ A : Matrix (Fin 2) (Fin 2) R, IsFull A → A.det ≠ 0 → IsNontriviallyClear A := by
  constructor
  · intro h A hA _
    exact (nontrivially_clear_iff_full R h 2 le_rfl A).mpr hA
  · exact BezoutReduction.reduction
