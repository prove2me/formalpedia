-- Prove2me | solution 1 for RomanivSagan2026.noncomm_local
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:57:42.457802+00:00
-- url     : https://prove2.me/submissions/f30f1812-8ecf-49e7-800e-199b1fa9c7b5

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open Matrix

open RomanivSagan2026

namespace P2M_bdfffa2b

section LocalRing

variable {R : Type*} [Ring R] [IsLocalRing R]

omit [IsLocalRing R] in
lemma idem_unit_eq_one {e : R} (he : e * e = e) (hu : IsUnit e) : e = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have := congrArg (fun x => (↑u⁻¹ : R) * x) he
  simpa using this

lemma isUnit_of_mul_eq_one_left' {a b : R} (h : b * a = 1) : IsUnit a := by
  have he : (a * b) * (a * b) = a * b := by
    rw [mul_assoc, ← mul_assoc b, h, one_mul]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := a * b) (b := 1 - a * b) (by abel)
    with h1 | h1
  · have hab : a * b = 1 := idem_unit_eq_one he h1
    exact ⟨⟨a, b, hab, h⟩, rfl⟩
  · have he' : (1 - a * b) * (1 - a * b) = 1 - a * b := by
      rw [sub_mul, mul_sub, mul_sub, he]
      simp
    have h2 := idem_unit_eq_one he' h1
    have hab : a * b = 0 := by
      have := congrArg (fun x => 1 - x) h2
      simpa using this
    have ha0 : a = 0 := by
      calc a = a * (b * a) := by rw [h, mul_one]
        _ = (a * b) * a := by rw [mul_assoc]
        _ = 0 := by rw [hab, zero_mul]
    rw [ha0, mul_zero] at h
    exact absurd h zero_ne_one

lemma isUnit_of_mul_eq_one_right' {a c : R} (h : a * c = 1) : IsUnit a := by
  have hc : IsUnit c := isUnit_of_mul_eq_one_left' h
  obtain ⟨u, rfl⟩ := hc
  have : a = ↑u⁻¹ := by
    calc a = a * (↑u * ↑u⁻¹) := by simp
      _ = (a * ↑u) * ↑u⁻¹ := by rw [mul_assoc]
      _ = ↑u⁻¹ := by rw [h, one_mul]
  rw [this]
  exact Units.isUnit _

lemma nu_mul_left (r : R) {a : R} (ha : ¬ IsUnit a) : ¬ IsUnit (r * a) := by
  rintro ⟨u, hu⟩
  apply ha
  apply isUnit_of_mul_eq_one_left' (b := ↑u⁻¹ * r)
  rw [mul_assoc, ← hu, Units.inv_mul]

lemma nu_mul_right (r : R) {a : R} (ha : ¬ IsUnit a) : ¬ IsUnit (a * r) := by
  rintro ⟨u, hu⟩
  apply ha
  apply isUnit_of_mul_eq_one_right' (c := r * ↑u⁻¹)
  rw [← mul_assoc, ← hu, Units.mul_inv]

lemma nu_add {a b : R} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : ¬ IsUnit (a + b) :=
  IsLocalRing.nonunits_add ha hb

omit [IsLocalRing R] in
lemma nu_neg {a : R} (ha : ¬ IsUnit a) : ¬ IsUnit (-a) := by
  rwa [IsUnit.neg_iff]

lemma nu_sub {a b : R} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : ¬ IsUnit (a - b) := by
  rw [sub_eq_add_neg]
  exact nu_add ha (nu_neg hb)

lemma nu_zero : ¬ IsUnit (0 : R) := not_isUnit_zero

lemma nu_sum {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, ¬ IsUnit (f i)) :
    ¬ IsUnit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact nu_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma unit_add_nu {x y : R} (hx : ¬ IsUnit x) (hy : IsUnit y) : IsUnit (x + y) := by
  by_contra h
  have := nu_sub h hx
  rw [add_sub_cancel_left] at this
  exact this hy

/-- `M` is injective modulo the maximal ideal: unimodular vectors are not sent into it. -/
def Inj {ι : Type*} [Fintype ι] (M : Matrix ι ι R) : Prop :=
  ∀ v : ι → R, (∃ j, IsUnit (v j)) → ∃ i, IsUnit ((M *ᵥ v) i)

omit [IsLocalRing R] in
lemma isUnit_submatrix_of {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} (e₁ e₂ : n ≃ m) (h : IsUnit A) : IsUnit (A.submatrix e₁ e₂) := by
  obtain ⟨B, hAB, hBA⟩ := isUnit_iff_exists.1 h
  refine isUnit_iff_exists.2 ⟨B.submatrix e₂ e₁, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hAB, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hBA, submatrix_one_equiv]

omit [IsLocalRing R] in
lemma isUnit_of_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} (e₁ e₂ : n ≃ m) (h : IsUnit (A.submatrix e₁ e₂)) : IsUnit A := by
  have := isUnit_submatrix_of e₁.symm e₂.symm h
  simpa [submatrix_submatrix] using this

omit [IsLocalRing R] in
lemma inj_submatrix {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m m R} (e₁ e₂ : n ≃ m)
    (h : Inj M) : Inj (M.submatrix e₁ e₂) := by
  rintro v ⟨j, hj⟩
  obtain ⟨i, hi⟩ := h (v ∘ e₂.symm) ⟨e₂ j, by simpa using hj⟩
  refine ⟨e₁.symm i, ?_⟩
  rw [submatrix_mulVec_equiv]
  simpa using hi

omit [IsLocalRing R] in
lemma isUnit_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m m R} {D : Matrix n n R}
    (hA : IsUnit A) (hD : IsUnit D) : IsUnit (fromBlocks A 0 0 D) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨d, rfl⟩ := hD
  refine isUnit_iff_exists.mpr ⟨fromBlocks (↑a⁻¹) 0 0 (↑d⁻¹), ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

omit [IsLocalRing R] in
lemma isUnit_fromBlocks_lower {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix n m R) :
    IsUnit (fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R)) := by
  refine isUnit_iff_exists.mpr ⟨fromBlocks 1 0 (-X) 1, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

omit [IsLocalRing R] in
lemma isUnit_fromBlocks_upper {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Y : Matrix m n R) :
    IsUnit (fromBlocks (1 : Matrix m m R) Y 0 (1 : Matrix n n R)) := by
  refine isUnit_iff_exists.mpr ⟨fromBlocks 1 (-Y) 0 1, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

omit [IsLocalRing R] in
lemma block_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D Dinv : Matrix n n R)
    (h1 : D * Dinv = 1) (h2 : Dinv * D = 1) (hS : IsUnit (A - B * Dinv * C)) :
    IsUnit (fromBlocks A B C D) := by
  have hD : IsUnit D := isUnit_iff_exists.2 ⟨Dinv, h1, h2⟩
  have hfac : fromBlocks A B C D = fromBlocks 1 (B * Dinv) 0 1 *
      fromBlocks (A - B * Dinv * C) 0 0 D * fromBlocks 1 0 (Dinv * C) 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    have e1 : B * Dinv * D = B := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    have e2 : D * (Dinv * C) = C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [e1, e2, ← Matrix.mul_assoc, sub_add_cancel]
  rw [hfac]
  exact ((isUnit_fromBlocks_upper _).mul (isUnit_fromBlocks_diag hS hD)).mul
    (isUnit_fromBlocks_lower _)

lemma inj_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D Dinv : Matrix n n R)
    (h1 : D * Dinv = 1) (hM : Inj (fromBlocks A B C D)) : Inj (A - B * Dinv * C) := by
  rintro u ⟨j, hj⟩
  let v : m ⊕ n → R := Sum.elim u (-(Dinv *ᵥ (C *ᵥ u)))
  obtain ⟨i, hi⟩ := hM v ⟨Sum.inl j, hj⟩
  have hv : fromBlocks A B C D *ᵥ v = Sum.elim ((A - B * Dinv * C) *ᵥ u) 0 := by
    rw [fromBlocks_mulVec]
    simp only [v, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · rw [sub_mulVec, mulVec_neg, mulVec_mulVec, mulVec_mulVec, sub_eq_add_neg,
        Matrix.mul_assoc]
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, h1, Matrix.one_mul, add_neg_cancel]
  rw [hv] at hi
  cases i with
  | inl i => exact ⟨i, hi⟩
  | inr i => exact absurd hi (by simp)

/-- Key lemma: a square matrix over a local ring that is injective modulo the maximal ideal is a
unit (Gaussian elimination). -/
lemma kl (n : ℕ) : ∀ M : Matrix (Fin n) (Fin n) R, Inj M → IsUnit M := by
  induction n with
  | zero => intro M _; exact isUnit_of_subsingleton M
  | succ n ih =>
    intro M hM
    classical
    obtain ⟨i, hi⟩ := hM (Pi.single (Fin.last n) 1) ⟨Fin.last n, by simp⟩
    rw [mulVec_single_one] at hi
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i (Fin.last n)
    let M1 := M.submatrix σ (Equiv.refl _)
    have hM1 : Inj M1 := inj_submatrix σ (Equiv.refl _) hM
    have hpiv : IsUnit (M1 (Fin.last n) (Fin.last n)) := by
      simpa [M1, σ] using hi
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let M2 := M1.submatrix e e
    have hM2 : Inj M2 := inj_submatrix e e hM1
    have hM2eq : M2 = fromBlocks M2.toBlocks₁₁ M2.toBlocks₁₂ M2.toBlocks₂₁ M2.toBlocks₂₂ :=
      (fromBlocks_toBlocks M2).symm
    obtain ⟨u, hu⟩ := hpiv
    let Dinv : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => ↑u⁻¹
    have hD : ∀ a b : Fin 1, M2.toBlocks₂₂ a b = ↑u := by
      intro a b
      fin_cases a
      fin_cases b
      rw [hu]
      simp [M2, e, toBlocks₂₂, finSumFinEquiv_apply_right]
      rfl
    have h1 : M2.toBlocks₂₂ * Dinv = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      rw [Matrix.mul_apply]
      simp [hD, Dinv]
    have h2 : Dinv * M2.toBlocks₂₂ = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      rw [Matrix.mul_apply]
      simp [hD, Dinv]
    have hS := inj_schur _ _ _ _ Dinv h1 (hM2eq ▸ hM2)
    have hSu := ih _ hS
    have hU2 : IsUnit M2 := by
      rw [hM2eq]
      exact block_unit _ _ _ _ Dinv h1 h2 hSu
    exact isUnit_of_submatrix σ (Equiv.refl _) (isUnit_of_submatrix e e hU2)

/-- Eigenvectors modulo the maximal ideal for distinct central eigenvalues are independent
modulo the maximal ideal. -/
lemma indep {n m : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : Fin m → R)
    (hdc : ∀ i x, d i * x = x * d i) (hdu : ∀ i j, i ≠ j → IsUnit (d i - d j))
    (v : Fin m → Fin n → R) (hv1 : ∀ i, ∃ j, IsUnit (v i j))
    (hv2 : ∀ i r, ¬ IsUnit ((A *ᵥ v i) r - d i * v i r)) :
    ∀ (s : Finset (Fin m)) (w : Fin m → R), (∀ r, ¬ IsUnit (∑ i ∈ s, v i r * w i)) →
      ∀ i ∈ s, ¬ IsUnit (w i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro w _ i hi; simp at hi
  | insert a s has ih =>
    intro w hw
    let w' : Fin m → R := fun i => (d i - d a) * w i
    have hcen' : ∀ i x, x * (d i - d a) = (d i - d a) * x := by
      intro i x
      rw [sub_mul, mul_sub, hdc i x, hdc a x]
    have hw' : ∀ r, ¬ IsUnit (∑ i ∈ s, v i r * w' i) := by
      intro r
      have hz : ¬ IsUnit ((∑ l, A r l * (∑ i ∈ insert a s, v i l * w i)) -
          d a * (∑ i ∈ insert a s, v i r * w i)) := by
        apply nu_sub
        · apply nu_sum
          intro l _
          exact nu_mul_left _ (hw l)
        · exact nu_mul_left _ (hw r)
      have hε : ¬ IsUnit (∑ i ∈ insert a s, ((A *ᵥ v i) r - d i * v i r) * w i) :=
        nu_sum _ _ (fun i _ => nu_mul_right _ (hv2 i r))
      have hL : (∑ l, A r l * (∑ i ∈ insert a s, v i l * w i)) -
          d a * (∑ i ∈ insert a s, v i r * w i) =
          ∑ i ∈ insert a s, ((A *ᵥ v i) r * w i - d a * (v i r * w i)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      have hR : ∑ i ∈ insert a s, ((A *ᵥ v i) r - d i * v i r) * w i +
          ∑ i ∈ s, v i r * w' i =
          ∑ i ∈ insert a s, ((A *ᵥ v i) r * w i - d a * (v i r * w i)) := by
        have hext : ∑ i ∈ s, v i r * w' i = ∑ i ∈ insert a s, v i r * w' i := by
          rw [Finset.sum_insert has]
          simp [w']
        rw [hext, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w']
        rw [← mul_assoc (v i r), hcen' i (v i r)]
        noncomm_ring
      have hfin : ∑ i ∈ s, v i r * w' i =
          ((∑ l, A r l * (∑ i ∈ insert a s, v i l * w i)) -
            d a * (∑ i ∈ insert a s, v i r * w i)) -
          ∑ i ∈ insert a s, ((A *ᵥ v i) r - d i * v i r) * w i := by
        rw [hL, ← hR]
        abel
      rw [hfin]
      exact nu_sub hz hε
    have hs : ∀ i ∈ s, ¬ IsUnit (w i) := by
      intro i hi hwi
      have hne : i ≠ a := fun h => has (h ▸ hi)
      exact ih w' hw' i hi ((hdu i a hne).mul hwi)
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · intro hwi
      obtain ⟨r, hr⟩ := hv1 i
      have hrest : ¬ IsUnit (∑ j ∈ s, v j r * w j) :=
        nu_sum _ _ (fun j hj => nu_mul_left _ (hs j hj))
      have htot := hw r
      rw [Finset.sum_insert has] at htot
      exact htot (by
        have := unit_add_nu hrest (hr.mul hwi)
        rwa [add_comm] at this)
    · exact hs i hi

/-- Core lemma: an `n × n` matrix over a local ring cannot have `n + 1` distinct central
eigenvalues modulo the maximal ideal. -/
lemma core {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : Fin (n + 1) → R)
    (hdc : ∀ i x, d i * x = x * d i) (hdu : ∀ i j, i ≠ j → IsUnit (d i - d j)) :
    ∃ i, IsUnit (A - diagonal (fun _ => d i)) := by
  classical
  by_contra h
  push Not at h
  have hv : ∀ i, ∃ v : Fin n → R, (∃ j, IsUnit (v j)) ∧
      ∀ r, ¬ IsUnit ((A *ᵥ v) r - d i * v r) := by
    intro i
    have hn : ¬ Inj (A - diagonal (fun _ => d i)) := fun hI => h i (kl n _ hI)
    simp only [Inj, not_forall, not_exists, exists_prop] at hn
    obtain ⟨v, hv1, hv2⟩ := hn
    refine ⟨v, hv1, fun r => ?_⟩
    have := hv2 r
    rwa [sub_mulVec, Pi.sub_apply, mulVec_diagonal] at this
  choose v hv1 hv2 using hv
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun r i => if hr : (r : ℕ) < n then v i ⟨r, hr⟩ else 0
  have hN : ¬ IsUnit N := by
    intro hu
    obtain ⟨X, hX, -⟩ := isUnit_iff_exists.1 hu
    have := congrFun (congrFun hX (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply] at this
    simp [N] at this
  have hNi : ¬ Inj N := fun hI => hN (kl (n + 1) N hI)
  simp only [Inj, not_forall, not_exists, exists_prop] at hNi
  obtain ⟨w, ⟨j, hj⟩, hw⟩ := hNi
  have hw' : ∀ r : Fin n, ¬ IsUnit (∑ i ∈ Finset.univ, v i r * w i) := by
    intro r
    have := hw (Fin.castSucc r)
    simpa [N, Matrix.mulVec, dotProduct] using this
  exact indep A d hdc hdu v hv1 hv2 Finset.univ w hw' j (Finset.mem_univ j) hj

omit [IsLocalRing R] in
lemma diag_comm {n : ℕ} (x : R) (hx : ∀ y, x * y = y * x) (M : Matrix (Fin n) (Fin n) R) :
    diagonal (fun _ => x) * M = M * diagonal (fun _ => x) := by
  ext i j
  simp [hx]

omit [IsLocalRing R] in
lemma isUnit_diag {n : ℕ} {x : R} (hx : IsUnit x) :
    IsUnit (diagonal (fun _ : Fin n => x)) := by
  obtain ⟨u, rfl⟩ := hx
  refine isUnit_iff_exists.2 ⟨diagonal (fun _ => (↑u⁻¹ : R)), ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    simp
  · rw [diagonal_mul_diagonal]
    simp

end LocalRing

end P2M_bdfffa2b

theorem solution {R : Type*} [Ring R] [IsLocalRing R] (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → R) (hcen : ∀ i x, c i * x = x * c i) (hcu : ∀ i, IsUnit (c i))
    (hinc : ∀ i j, i ≠ j → IsUnit (c i - c j)) (A : Matrix (Fin n) (Fin n) R) :
    IsStrongly2Good A := by
  classical
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, h1⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  by_cases hA : IsUnit A
  · obtain ⟨u0, hu0⟩ := hcu i0
    have hc0 : ∀ x, Commute (↑u0 : R) x := fun x => by
      show (↑u0 : R) * x = x * ↑u0
      rw [hu0]
      exact hcen i0 x
    let a : R := c i1 * ↑u0⁻¹
    have ha_cen : ∀ x, a * x = x * a := by
      intro x
      simp only [a]
      rw [mul_assoc, ((hc0 x).units_inv_left).eq, ← mul_assoc, hcen i1 x, mul_assoc]
    have ha_unit : IsUnit a := (hcu i1).mul (Units.isUnit _)
    have h1a : 1 - a = (c i0 - c i1) * ↑u0⁻¹ := by
      rw [sub_mul, ← hu0, Units.mul_inv]
    have h1a_unit : IsUnit (1 - a) := by
      rw [h1a]
      exact (hinc i0 i1 hi01).mul (Units.isUnit _)
    have h1a_cen : ∀ x, (1 - a) * x = x * (1 - a) := by
      intro x
      rw [sub_mul, mul_sub, one_mul, mul_one, ha_cen]
    refine ⟨A * diagonal (fun _ => 1 - a), A * diagonal (fun _ => a),
      hA.mul (P2M_bdfffa2b.isUnit_diag h1a_unit), hA.mul (P2M_bdfffa2b.isUnit_diag ha_unit),
      ?_, ?_⟩
    · rw [← Matrix.mul_add, diagonal_add]
      simp
    · have e1 := P2M_bdfffa2b.diag_comm (1 - a) h1a_cen A
      have e2 := P2M_bdfffa2b.diag_comm a ha_cen A
      have e3 : diagonal (fun _ : Fin n => 1 - a) * diagonal (fun _ => a) =
          diagonal (fun _ => a) * diagonal (fun _ => 1 - a) := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ha_cen]
      calc A * diagonal (fun _ => 1 - a) * (A * diagonal (fun _ => a))
          = A * (diagonal (fun _ => 1 - a) * A) * diagonal (fun _ => a) := by
            simp only [Matrix.mul_assoc]
        _ = A * A * (diagonal (fun _ => 1 - a) * diagonal (fun _ => a)) := by
            rw [e1]; simp only [Matrix.mul_assoc]
        _ = A * A * (diagonal (fun _ => a) * diagonal (fun _ => 1 - a)) := by rw [e3]
        _ = A * (diagonal (fun _ => a) * A) * diagonal (fun _ => 1 - a) := by
            rw [e2]; simp only [Matrix.mul_assoc]
        _ = A * diagonal (fun _ => a) * (A * diagonal (fun _ => 1 - a)) := by
            simp only [Matrix.mul_assoc]
  · let d : Fin (n + 1) → R := Fin.cons 0 c
    have hdc : ∀ i x, d i * x = x * d i := by
      intro i x
      cases i using Fin.cases with
      | zero => simp [d]
      | succ j => simpa [d] using hcen j x
    have hdu : ∀ i j, i ≠ j → IsUnit (d i - d j) := by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa [d] using (hcu j).neg
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa [d] using hcu i
        | succ j =>
          have : i ≠ j := fun h => hij (h ▸ rfl)
          simpa [d] using hinc i j this
    obtain ⟨i, hi⟩ := P2M_bdfffa2b.core A d hdc hdu
    cases i using Fin.cases with
    | zero =>
      exfalso
      apply hA
      simpa [d] using hi
    | succ j =>
      have hi' : IsUnit (A - diagonal (fun _ => c j)) := by simpa [d] using hi
      refine ⟨A - diagonal (fun _ => c j), diagonal (fun _ => c j), hi',
        P2M_bdfffa2b.isUnit_diag (hcu j), by simp, ?_⟩
      have e := P2M_bdfffa2b.diag_comm (c j) (hcen j) A
      rw [Matrix.sub_mul, Matrix.mul_sub, e]
