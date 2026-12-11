-- Prove2me | solution 1 for SU2Eposic.Extreme.corollary_2_13
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:38:33.006423+00:00
-- url     : https://prove2.me/submissions/604766ee-8965-42de-913b-4370da2fffd1

import Mathlib
import Definitions.hex_de.hex_05.Def_SU2Eposic_Extreme_Choi

namespace SU2Eposic.Extreme

open scoped Matrix Kronecker ComplexConjugate
open Matrix MvPolynomial

/-! Polynomial coordinates and simultaneous substitution. -/

private def biWeight : Fin 4 → ℤ × ℤ := ![(1, 0), (1, 0), (0, 1), (0, 1)]
private abbrev Bi (a b : ℤ) (p : Poly) := p.IsWeightedHomogeneous biWeight (a, b)

private lemma biWeight_expo (s : Fin 4 →₀ ℕ) :
    Finsupp.weight biWeight s = ((s 0 : ℤ) + s 1, (s 2 : ℤ) + s 3) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  ext <;> simp [Fin.sum_univ_four, biWeight, add_assoc]

private lemma expo_ext (s : Fin 4 →₀ ℕ) : expo (s 0) (s 1) (s 2) (s 3) = s := by
  ext i
  fin_cases i <;> simp [expo]

private lemma expo_entries (a b c d : ℕ) :
    expo a b c d 0 = a ∧ expo a b c d 1 = b ∧ expo a b c d 2 = c ∧ expo a b c d 3 = d := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp [expo, h02, h03, h12, h13, h23, Ne.symm h02, Ne.symm h03,
    Ne.symm h12, Ne.symm h13]

private lemma X_pow_exp (a b c d : ℕ) :
    (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d : Poly) = monomial (expo a b c d) 1 := by
  simp only [X_pow_eq_monomial, monomial_mul, mul_one, expo]

private lemma normX_pos (m i : ℕ) : 0 < normX m i := by
  unfold normX
  positivity

private lemma normX_ne (m i : ℕ) : (normX m i : ℂ) ≠ 0 := by
  exact_mod_cast (normX_pos m i).ne'

private lemma canonXY_monomial (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    canonXY m n i j = monomial (expo i (m - i) j (n - j))
      (((normX m i : ℂ) * (normX n j : ℂ))⁻¹) := by
  unfold canonXY
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (X 1 ^ (m - i)),
    ← mul_assoc (X 0 ^ (i : ℕ)), ← mul_assoc (X 0 ^ (i : ℕ)), X_pow_exp, C_mul_monomial]
  push_cast
  simp

private lemma canonX_monomial (m : ℕ) (i : Fin (m + 1)) :
    canonX m i = monomial (expo i (m - i) 0 0) ((normX m i : ℂ)⁻¹) := by
  have hp := X_pow_exp i (m - i) 0 0
  simp only [pow_zero, mul_one] at hp
  unfold canonX
  rw [mul_assoc, hp, C_mul_monomial, mul_one]
  push_cast
  rfl

private lemma reconstructXY {m n : ℕ} {p : Poly} (hp : Bi m n p) :
    ∑ i : Fin (m + 1) × Fin (n + 1), coordXY m n p i • canonXY m n i.1 i.2 = p := by
  classical
  ext s
  simp only [coeff_sum, canonXY_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
  have key : ∀ i : Fin (m + 1) × Fin (n + 1),
      s = expo i.1 (m - i.1) i.2 (n - i.2) →
      (i.1 : ℕ) = s 0 ∧ (i.2 : ℕ) = s 2 := by
    intro i hi
    rw [hi]
    exact ⟨(expo_entries _ _ _ _).1.symm, (expo_entries _ _ _ _).2.2.1.symm⟩
  by_cases hd : s 0 + s 1 = m ∧ s 2 + s 3 = n
  · let i : Fin (m + 1) × Fin (n + 1) :=
      (⟨s 0, by have := hd.1; omega⟩, ⟨s 2, by have := hd.2; omega⟩)
    have he : s = expo i.1 (m - i.1) i.2 (n - i.2) := by
      have h1 : m - s 0 = s 1 := by omega
      have h3 : n - s 2 = s 3 := by omega
      change s = expo (s 0) (m - s 0) (s 2) (n - s 2)
      rw [h1, h3, expo_ext]
    rw [Finset.sum_eq_single i]
    · rw [if_pos he.symm]
      change coordXY m n p i * _ = _
      unfold coordXY
      rw [← he, Complex.ofReal_mul]
      have hn := mul_ne_zero (normX_ne m i.1) (normX_ne n i.2)
      grind [inv_mul_cancel₀]
    · intro j _ hj
      apply mul_eq_zero_of_right
      rw [if_neg]
      intro H
      have hh := key j H.symm
      apply hj
      exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)
    · simp
  · have hz : coeff s p = 0 := by
      by_contra hn
      have he := hp hn
      rw [biWeight_expo] at he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      exact hd ⟨by exact_mod_cast he₁, by exact_mod_cast he₂⟩
    rw [hz]
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    rw [if_neg]
    intro he
    apply hd
    rw [← he]
    obtain ⟨h0, h1, h2, h3⟩ := expo_entries (↑i.1) (m - i.1) (↑i.2) (n - i.2)
    have := i.1.isLt
    have := i.2.isLt
    omega

private lemma canonX_bi (m : ℕ) (i : Fin (m + 1)) : Bi m 0 (canonX m i) := by
  rw [canonX_monomial]
  apply isWeightedHomogeneous_monomial
  rw [biWeight_expo]
  obtain ⟨h0,h1,h2,h3⟩ := expo_entries (↑i) (m - i) 0 0
  rw [h0,h1,h2,h3]
  have := i.isLt
  simp only [Nat.cast_zero, add_zero, Prod.mk.injEq, and_true]
  omega

private lemma normX_zero : normX 0 0 = 1 := by simp [normX]

private lemma canonXY_zero_right (m : ℕ) (i : Fin (m + 1)) (j : Fin (0 + 1)) :
    canonXY m 0 i j = canonX m i := by
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [canonXY_monomial, canonX_monomial, normX_zero]

private lemma coordXY_zero_right (m : ℕ) (p : Poly) (i : Fin (m + 1)) (j : Fin (0 + 1)) :
    coordXY m 0 p (i,j) = coordX m p i := by
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [coordXY, coordX, normX_zero]

private lemma reconstructX {m : ℕ} {p : Poly} (hp : Bi m 0 p) :
    ∑ i : Fin (m + 1), coordX m p i • canonX m i = p := by
  simpa [Fintype.sum_prod_type, canonXY_zero_right, coordXY_zero_right] using reconstructXY hp

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def substXY (g : Mat2) : Fin 4 → Poly :=
  ![C (g 0 0) * X 0 + C (g 1 0) * X 1, C (g 0 1) * X 0 + C (g 1 1) * X 1,
    C (g 0 0) * X 2 + C (g 1 0) * X 3, C (g 0 1) * X 2 + C (g 1 1) * X 3]

private lemma subst_bi {f : Fin 4 → Poly} (hf : ∀ i, f i ∈
    weightedHomogeneousSubmodule ℂ biWeight (biWeight i)) {p : Poly} {a b : ℤ}
    (hp : Bi a b p) : Bi a b (aeval f p) := by
  change p.IsWeightedHomogeneous biWeight (a,b) at hp
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hp
  induction hp using Submodule.span_induction with
  | zero => simp only [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | smul a p _ hp => rw [map_smul]; exact (weightedHomogeneousSubmodule ..).smul_mem a hp
  | mem q hq =>
    obtain ⟨s, hs, rfl⟩ := hq
    change Bi a b (aeval f (AddMonoidAlgebra.single s 1))
    rw [MvPolynomial.single_eq_monomial, aeval_monomial, map_one, one_mul]
    change Finsupp.weight biWeight s = (a,b) at hs
    change (s.prod fun i k => f i ^ k).IsWeightedHomogeneous biWeight (a,b)
    rw [← hs]
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
    induction s.support using Finset.induction_on with
    | empty => simp; exact isWeightedHomogeneous_one ℂ _
    | insert i u hi hu =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ((hf i : (f i).IsWeightedHomogeneous biWeight (biWeight i)).pow _).mul hu

private lemma affineX_bi (a b : ℂ) : Bi 1 0 (C a * X 0 + C b * X 1) := by
  exact ((isWeightedHomogeneous_C biWeight a).mul (isWeightedHomogeneous_X ℂ biWeight 0)).add
    ((isWeightedHomogeneous_C biWeight b).mul (isWeightedHomogeneous_X ℂ biWeight 1))

private lemma affineY_bi (a b : ℂ) : Bi 0 1 (C a * X 2 + C b * X 3) := by
  exact ((isWeightedHomogeneous_C biWeight a).mul (isWeightedHomogeneous_X ℂ biWeight 2)).add
    ((isWeightedHomogeneous_C biWeight b).mul (isWeightedHomogeneous_X ℂ biWeight 3))

private lemma substXY_preserves (g : Mat2) {p : Poly} {a b : ℤ} (hp : Bi a b p) :
    Bi a b (aeval (substXY g) p) := by
  refine subst_bi (fun i => ?_) hp
  fin_cases i
  · exact affineX_bi _ _
  · exact affineX_bi _ _
  · exact affineY_bi _ _
  · exact affineY_bi _ _

private lemma substXY_canonX (g : Mat2) (m : ℕ) (i : Fin (m + 1)) :
    aeval (substXY g) (canonX m i) = aeval (actSubst g) (canonX m i) := by
  simp only [canonX, map_mul, aeval_C, map_pow, aeval_X]
  rfl

private noncomputable def rep (m : ℕ) (g : Mat2) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => coordX m (aeval (actSubst g) (canonX m j)) i

private lemma rep_expansion (g : Mat2) (m : ℕ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), rep m g j i • canonX m j = aeval (substXY g) (canonX m i) := by
  have hp := substXY_preserves g (canonX_bi m i)
  simpa only [rep, Matrix.of_apply, substXY_canonX] using reconstructX hp

private lemma deltaYX_bi {p : Poly} {a b : ℤ} (hp : Bi a b p) :
    Bi (a - 1) (b + 1) (deltaYX p) := by
  change Bi (a - 1) (b + 1) (X 2 * pderiv 0 p + X 3 * pderiv 1 p)
  have h0 : ((a-1,b) : ℤ × ℤ) + biWeight 0 = (a,b) := by
    simp [biWeight]
  have h1 : ((a-1,b) : ℤ × ℤ) + biWeight 1 = (a,b) := by
    simp [biWeight]
  have hdeg (i : Fin 4) (hi : biWeight i = (0,1)) :
      biWeight i + ((a-1,b) : ℤ × ℤ) = (a-1,b+1) := by simp [hi, add_comm]
  apply IsWeightedHomogeneous.add
  · simpa only [hdeg 2 rfl] using (isWeightedHomogeneous_X ℂ biWeight 2).mul (hp.pderiv h0)
  · simpa only [hdeg 3 rfl] using (isWeightedHomogeneous_X ℂ biWeight 3).mul (hp.pderiv h1)

private lemma gammaXY_bi {p : Poly} {a b : ℤ} (hp : Bi a b p) :
    Bi (a + 1) (b + 1) (gammaXY p) := by
  change Bi (a + 1) (b + 1) ((X 0 * X 3 - X 2 * X 1) * p)
  have hd : Bi 1 1 (X 0 * X 3 - X 2 * X 1) := by
    exact ((isWeightedHomogeneous_X ℂ biWeight 0).mul (isWeightedHomogeneous_X ℂ biWeight 3)).sub
      ((isWeightedHomogeneous_X ℂ biWeight 2).mul (isWeightedHomogeneous_X ℂ biWeight 1))
  simpa [Bi, add_comm] using hd.mul hp

private lemma deltaYX_pow_bi {p : Poly} {a b : ℤ} (hp : Bi a b p) (k : ℕ) :
    Bi (a - k) (b + k) ((deltaYX ^ k) p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    simpa only [Nat.cast_succ, sub_add_eq_sub_sub, ← add_assoc] using deltaYX_bi ih

private lemma gammaXY_pow_bi {p : Poly} {a b : ℤ} (hp : Bi a b p) (k : ℕ) :
    Bi (a + k) (b + k) ((gammaXY ^ k) p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    simpa only [Nat.cast_succ, ← add_assoc] using gammaXY_bi ih

private lemma deltaYX_X (i : Fin 4) : deltaYX (X i) = ![X 2, X 3, 0, 0] i := by
  change X 2 * pderiv 0 (X i) + X 3 * pderiv 1 (X i) = _
  fin_cases i <;> simp [pderiv_X]

private lemma deltaYX_C (a : ℂ) : deltaYX (C a) = 0 := by
  change X 2 * pderiv 0 (C a : Poly) + X 3 * pderiv 1 (C a) = 0
  simp

private lemma deltaYX_mul (p q : Poly) : deltaYX (p * q) = p * deltaYX q + deltaYX p * q := by
  change X 2 * pderiv 0 (p * q) + X 3 * pderiv 1 (p * q) =
    p * (X 2 * pderiv 0 q + X 3 * pderiv 1 q) +
      (X 2 * pderiv 0 p + X 3 * pderiv 1 p) * q
  simp only [pderiv_mul]
  ring

private lemma subst_deltaYX (g : Mat2) (p : Poly) :
    aeval (substXY g) (deltaYX p) = deltaYX (aeval (substXY g) p) := by
  have hX (i : Fin 4) : aeval (substXY g) (deltaYX (X i)) = deltaYX (aeval (substXY g) (X i : Poly)) := by
    simp only [aeval_X, deltaYX_X]
    fin_cases i <;>
      simp [substXY, map_add, deltaYX_mul, deltaYX_C, deltaYX_X]
  induction p using MvPolynomial.induction_on with
  | C a => simp [deltaYX_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [deltaYX_mul, map_mul, map_add, hp, hX]

set_option maxHeartbeats 1000000 in
private lemma subst_gammaXY (g : Mat2) (hg : g.det = 1) (p : Poly) :
    aeval (substXY g) (gammaXY p) = gammaXY (aeval (substXY g) p) := by
  have he (x : Poly) : gammaXY x = (X 0 * X 3 - X 2 * X 1) * x := rfl
  rw [he, he, map_mul]
  apply congrArg (fun x : Poly => x * aeval (substXY g) p)
  simp only [map_mul, map_sub, aeval_X]
  have hdet := congrArg (C : ℂ →+* Poly) hg
  rw [Matrix.det_fin_two] at hdet
  simp only [map_sub, map_mul, map_one] at hdet
  simp only [substXY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (X 0 * X 3 - X 2 * X 1) * hdet

private lemma comm_apply_pow (A : Poly →ₗ[ℂ] Poly) (B : Module.End ℂ Poly)
    (h : ∀ p, A (B p) = B (A p)) (k : ℕ) (p : Poly) : A ((B ^ k) p) = (B ^ k) (A p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ', Module.End.mul_apply, h, ih]

private noncomputable def shiftXY : Poly →ₐ[ℂ] Poly :=
  aeval (![X 2, X 3, X 0, X 1] : Fin 4 → Poly)

set_option maxHeartbeats 700000 in
private lemma canon_tensor (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    canonX m i * shiftXY (canonX n j) = canonXY m n i j := by
  have hc (x y : ℝ) : ((x⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) = (((x * y)⁻¹ : ℝ) : ℂ) := by
    push_cast
    exact (mul_inv _ _).symm
  simp only [canonX, canonXY, map_mul, map_pow, shiftXY, aeval_X, aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have he : (algebraMap ℂ Poly) (((normX n j)⁻¹ : ℝ) : ℂ) =
      C (((normX n j)⁻¹ : ℝ) : ℂ) := rfl
  rw [he, ← hc, map_mul]
  ring

private lemma subst_shift (g : Mat2) (p : Poly) :
    aeval (substXY g) (shiftXY p) = shiftXY (aeval (substXY g) p) := by
  change ((aeval (substXY g)).comp shiftXY) p = (shiftXY.comp (aeval (substXY g))) p
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) p
  intro i
  fin_cases i <;> simp [substXY, shiftXY]

private lemma tensor_expansion (g : Mat2) (m n : ℕ) (ij : Fin (m + 1) × Fin (n + 1)) :
    ∑ k : Fin (m + 1) × Fin (n + 1),
      (rep m g ⊗ₖ rep n g) k ij • canonXY m n k.1 k.2 =
      aeval (substXY g) (canonXY m n ij.1 ij.2) := by
  rw [← canon_tensor, map_mul, subst_shift, ← rep_expansion, ← rep_expansion,
    map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    canon_tensor]
  rw [Fintype.sum_prod_type]
  rfl

private lemma coordXY_canonXY (m n : ℕ) (i j : Fin (m + 1) × Fin (n + 1)) :
    coordXY m n (canonXY m n j.1 j.2) i = if i = j then 1 else 0 := by
  unfold coordXY
  rw [canonXY_monomial, coeff_monomial, Complex.ofReal_mul]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    exact mul_inv_cancel₀ (mul_ne_zero (normX_ne _ _) (normX_ne _ _))
  · have hh : expo (↑j.1) (m - ↑j.1) (↑j.2) (n - ↑j.2) ≠
        expo (↑i.1) (m - ↑i.1) (↑i.2) (n - ↑i.2) := by
      intro he
      apply h
      have hh0 := DFunLike.congr_fun he 0
      have hh2 := DFunLike.congr_fun he 2
      rw [(expo_entries _ _ _ _).1, (expo_entries _ _ _ _).1] at hh0
      rw [(expo_entries _ _ _ _).2.2.1, (expo_entries _ _ _ _).2.2.1] at hh2
      exact Prod.ext (Fin.ext hh0.symm) (Fin.ext hh2.symm)
    simp [h, hh]

private lemma coordXY_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (m n : ℕ)
    (i : Fin (m + 1) × Fin (n + 1)) :
    coordXY m n (∑ j ∈ s, f j) i = ∑ j ∈ s, coordXY m n (f j) i := by
  simp [coordXY, coeff_sum, Finset.mul_sum]

private lemma coordXY_smul (m n : ℕ) (i : Fin (m + 1) × Fin (n + 1)) (a : ℂ) (p : Poly) :
    coordXY m n (a • p) i = a * coordXY m n p i := by
  simp only [coordXY, coeff_smul, smul_eq_mul]
  ring

private lemma substXY_coords (g : Mat2) {p : Poly} {m n : ℕ} (hp : Bi m n p)
    (i : Fin (m + 1) × Fin (n + 1)) :
    coordXY m n (aeval (substXY g) p) i =
      ∑ k : Fin (m + 1) × Fin (n + 1), (rep m g ⊗ₖ rep n g) i k * coordXY m n p k := by
  conv_lhs => rw [← reconstructXY hp, map_sum]
  simp only [map_smul, ← tensor_expansion, coordXY_sum, coordXY_smul, coordXY_canonXY,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm _ (coordXY m n p _)]

private noncomputable def embedPoly (m n h : ℕ) : Module.End ℂ Poly :=
  ((Real.sqrt (c m n h) : ℝ) : ℂ) • (gammaXY ^ h * deltaYX ^ (n - h))

private lemma embedPoly_bi {r m n h : ℕ} (hr : r + 2*h = m+n) (_hm : h ≤ m) (hn : h ≤ n)
    {p : Poly} (hp : Bi r 0 p) : Bi m n (embedPoly m n h p) := by
  have hd := deltaYX_pow_bi hp (n - h)
  have hg := gammaXY_pow_bi hd h
  have hx : (r : ℤ) - (↑(n-h) : ℤ) + h = m := by omega
  have hy : (0 : ℤ) + (↑(n-h) : ℤ) + h = n := by omega
  rw [hx,hy] at hg
  exact (weightedHomogeneousSubmodule ..).smul_mem _ hg

private lemma embedPoly_comm (g : Mat2) (hg : g.det = 1) (m n h : ℕ) (p : Poly) :
    aeval (substXY g) (embedPoly m n h p) = embedPoly m n h (aeval (substXY g) p) := by
  simp only [embedPoly, LinearMap.smul_apply, Module.End.mul_apply, map_smul]
  congr 1
  have h₁ := comm_apply_pow (aeval (substXY g)).toLinearMap gammaXY (subst_gammaXY g hg) h ((deltaYX ^ (n - h)) p)
  have h₂ := comm_apply_pow (aeval (substXY g)).toLinearMap deltaYX (subst_deltaYX g) (n - h) p
  simp only [AlgHom.toLinearMap_apply] at h₁ h₂
  rw [h₁, h₂]

private lemma alpha_equivariant {r m n h : ℕ} (hr : r + 2*h = m+n) (hm : h ≤ m) (hn : h ≤ n)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (rho m g ⊗ₖ rho n g) * alpha r m n h = alpha r m n h * rho r g := by
  ext ij i
  change (∑ k, (rep m (↑g) ⊗ₖ rep n (↑g)) ij k * coordXY m n (embedPoly m n h (canonX r i)) k) =
    ∑ k, coordXY m n (embedPoly m n h (canonX r k)) ij * rep r (↑g) k i
  rw [← substXY_coords (↑g) (embedPoly_bi hr hm hn (canonX_bi r i)),
    embedPoly_comm _ g.2.2, ← rep_expansion, map_sum, coordXY_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [map_smul, coordXY_smul, mul_comm]

/-! The signed reversal and its action on the adjoint products. -/

private lemma val_rev_add (k : ℕ) (i : Fin (k + 1)) : (i.rev : ℕ) + i = k := by
  simp [Fin.val_rev]
  omega

private lemma rev_eq_iff (k : ℕ) (i j : Fin (k + 1)) : i = j.rev ↔ (i : ℕ) + j = k := by
  rw [Fin.ext_iff]
  have := val_rev_add k j
  omega

private lemma J_adjoint_mul (k : ℕ) : (J k)ᴴ * J k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply,
    ← rev_eq_iff, apply_ite star, star_zero, star_pow, star_neg, star_one, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst j
      simp [← mul_pow]
    · have hr : i.rev ≠ j.rev := fun h => hij (Fin.rev_injective h)
      simp [hij, hr]
  · intro a _ ha
    simp [ha]
  · simp

private abbrev twist (m n : ℕ) : Matrix (Fin (m + 1) × Fin (n + 1))
    (Fin (m + 1) × Fin (n + 1)) ℂ :=
  (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ J n

private lemma twist_adjoint_mul (m n : ℕ) : (twist m n)ᴴ * twist m n = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, J_adjoint_mul, Matrix.one_kronecker_one]

private lemma eta_adjoint_mul_of_alpha (r m n h s j : ℕ) :
    (eta r m n h)ᴴ * eta s m n j = (alpha r m n h)ᴴ * alpha s m n j := by
  change (twist m n * alpha r m n h)ᴴ * (twist m n * alpha s m n j) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((twist m n)ᴴ),
    twist_adjoint_mul, Matrix.one_mul]

private lemma eta_equivariant_of_alpha {r m n h : ℕ}
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hJ : rhoConj n g * J n = J n * rho n g)
    (hα : (rho m g ⊗ₖ rho n g) * alpha r m n h = alpha r m n h * rho r g) :
    (rho m g ⊗ₖ rhoConj n g) * eta r m n h = eta r m n h * rho r g := by
  change _ * (twist m n * alpha r m n h) = (twist m n * alpha r m n h) * _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (twist m n), ← hα, ← Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hJ]

private lemma q_selfAdjoint (m n h : ℕ) : (q m n h)ᴴ = q m n h := by
  simp [q, Matrix.conjTranspose_mul]

private lemma q_idempotent_of_eta (m n h : ℕ)
    (hi : (eta (m + n - 2 * h) m n h)ᴴ * eta (m + n - 2 * h) m n h = 1) :
    q m n h * q m n h = q m n h := by
  unfold q
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (eta (m + n - 2 * h) m n h), hi, Matrix.mul_one]

private lemma q_mul_eq_zero_of_eta (m n h j : ℕ)
    (ho : (eta (m + n - 2 * h) m n h)ᴴ * eta (m + n - 2 * j) m n j = 0) :
    q m n h * q m n j = 0 := by
  unfold q
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (eta (m + n - 2 * j) m n j), ho,
    Matrix.mul_zero, Matrix.zero_mul]

/-! Equivariance of the signed reversal. -/

private lemma coordX_canonX (m : ℕ) (i j : Fin (m + 1)) :
    coordX m (canonX m j) i = if i = j then 1 else 0 := by
  simpa [canonXY_zero_right, coordXY_zero_right] using
    coordXY_canonXY m 0 (i,0) (j,0)

private lemma coordX_smul (m : ℕ) (i : Fin (m + 1)) (a : ℂ) (p : Poly) :
    coordX m (a • p) i = a * coordX m p i := by
  simpa only [coordXY_zero_right] using coordXY_smul m 0 (i,0) a p

private lemma coordX_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (m : ℕ) (i : Fin (m+1)) :
    coordX m (∑ j ∈ s, f j) i = ∑ j ∈ s, coordX m (f j) i := by
  simp [coordX, coeff_sum, Finset.mul_sum]

private lemma actSubst_mul (g u : Mat2) (p : Poly) :
    aeval (actSubst (g * u)) p = aeval (actSubst g) (aeval (actSubst u) p) := by
  change (aeval (actSubst (g * u))) p =
    ((aeval (actSubst g)).comp (aeval (actSubst u))) p
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) p
  intro i
  fin_cases i <;>
    simp [actSubst, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] <;> ring

private lemma rep_mul (m : ℕ) (g u : Mat2) : rep m (g * u) = rep m g * rep m u := by
  ext i j
  change coordX m (aeval (actSubst (g*u)) (canonX m j)) i =
    ∑ k, rep m g i k * rep m u k j
  rw [actSubst_mul, ← substXY_canonX u, ← rep_expansion, map_sum, coordX_sum]
  simp only [map_smul, coordX_smul, rep, Matrix.of_apply, mul_comm _ (coordX _ (aeval (actSubst g) _) _)]

private lemma rep_conj (m : ℕ) (g : Mat2) : rep m (g.map (starRingEnd ℂ)) = (rep m g).map (starRingEnd ℂ) := by
  have ha (p : Poly) :
      map (starRingEnd ℂ) (aeval (actSubst g) p) =
      aeval (actSubst (g.map (starRingEnd ℂ))) (map (starRingEnd ℂ) p) := by
    change ((map (starRingEnd ℂ)).comp (aeval (actSubst g)).toRingHom) p =
      ((aeval (actSubst (g.map (starRingEnd ℂ)))).toRingHom.comp (map (starRingEnd ℂ))) p
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext ?_ ?_) p
    · intro r
      simp [AlgHom.toRingHom_eq_coe]
    · intro i
      fin_cases i <;> simp [AlgHom.toRingHom_eq_coe, actSubst]
  ext i j
  have ht : map (starRingEnd ℂ) (canonX m j) = canonX m j := by
    simp [canonX, map_mul, map_pow]
  change coordX m (aeval (actSubst (g.map (starRingEnd ℂ))) (canonX m j)) i =
    starRingEnd ℂ (coordX m (aeval (actSubst g) (canonX m j)) i)
  have hh := ha (canonX m j)
  rw [ht] at hh
  rw [← hh]
  simp only [coordX, coeff_map, map_mul]
  rw [show (starRingEnd ℂ) (normX m i : ℂ) = (normX m i : ℂ) from Complex.conj_ofReal _]

private abbrev gZero : Mat2 := !![0, 1; -1, 0]

private lemma gZero_conj_comm (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (g : Mat2).map (starRingEnd ℂ) * gZero = gZero * (g : Mat2) := by
  let G : Mat2 := g
  have hu : G * Gᴴ = 1 := mem_unitaryGroup_iff.mp g.2.1
  have hd : G.det = 1 := g.2.2
  have hadj : Gᴴ = G.adjugate := by
    calc
      Gᴴ = G.adjugate * G * Gᴴ := by rw [adjugate_mul, hd, one_smul, Matrix.one_mul]
      _ = G.adjugate := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have e00 : star (G 0 0) = G 1 1 := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using
      congrArg (fun M : Mat2 => M 0 0) hadj
  have e01 : star (G 0 1) = -G 1 0 := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using
      congrArg (fun M : Mat2 => M 1 0) hadj
  have e10 : star (G 1 0) = -G 0 1 := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using
      congrArg (fun M : Mat2 => M 0 1) hadj
  have e11 : star (G 1 1) = G 0 0 := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using
      congrArg (fun M : Mat2 => M 1 1) hadj
  change G.map (starRingEnd ℂ) * gZero = gZero * G
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change -star (G 0 1) = G 1 0
    rw [e01, neg_neg]
  · exact e00
  · rw [show (starRingEnd ℂ) (G 1 1) = G 0 0 from e11]
  · exact e10

private lemma rep_gZero (m : ℕ) : rep m gZero = J m := by
  have hRev (j : Fin (m+1)) : (j.rev : ℕ) = m - j := by simp [Fin.val_rev]
  have hn (j : Fin (m+1)) : normX m (m-j) = normX m j := by
    unfold normX
    have := j.isLt
    rw [show m - (m - (j : ℕ)) = j by omega, mul_comm]
  have hcol (j : Fin (m+1)) :
      aeval (actSubst gZero) (canonX m j) = (-1 : ℂ) ^ (j : ℕ) • canonX m j.rev := by
    have hx0 : aeval (actSubst gZero) (X 0 : Poly) = -X 1 := by simp [actSubst]
    have hx1 : aeval (actSubst gZero) (X 1 : Poly) = X 0 := by simp [actSubst]
    have hm : m - (m - (j : ℕ)) = j := by have := j.isLt; omega
    simp only [canonX, map_mul, map_pow, aeval_C, hx0, hx1, hRev, hn, hm, smul_eq_C_mul]
    rw [show -(X 1 : Poly) = C (-1) * X 1 by simp, mul_pow, ← map_pow]
    change C _ * _ * _ = C _ * (C _ * _ * _)
    simp only [mul_comm, mul_left_comm]
  ext i j
  change coordX m (aeval (actSubst gZero) (canonX m j)) i = _
  rw [hcol, coordX_smul, coordX_canonX]
  simp [J, ← rev_eq_iff, mul_ite]

private lemma J_intertwines (m : ℕ) (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoConj m g * J m = J m * rho m g := by
  change (rep m (↑g)).map (starRingEnd ℂ) * J m = J m * rep m (↑g)
  rw [← rep_conj, ← rep_gZero, ← rep_mul, ← rep_mul, gZero_conj_comm g]
/-! The commutant of a single irreducible representation. -/

private noncomputable def torus (z : ℂ) (hz : z * star z = 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨!![z,0;0,star z], mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩⟩
  · change (!![z,0;0,star z] : Mat2) * (!![z,0;0,star z] : Mat2)ᴴ = 1
    have hz' : star z * z = 1 := by rwa [mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact hz
    · exact hz'
  · simpa [Matrix.det_fin_two] using hz

private lemma rho_torus (m : ℕ) (z : ℂ) (hz : z * star z = 1) :
    rho m (torus z hz) = Matrix.diagonal (fun i : Fin (m+1) => z ^ (i : ℕ) * star z ^ (m-i)) := by
  have he (j : Fin (m+1)) : aeval (actSubst (↑(torus z hz))) (canonX m j) =
      (z ^ (j : ℕ) * star z ^ (m-j)) • canonX m j := by
    have h0 : aeval (actSubst (↑(torus z hz))) (X 0 : Poly) = C z * X 0 := by
      simp [actSubst, torus]
    have h1 : aeval (actSubst (↑(torus z hz))) (X 1 : Poly) = C (star z) * X 1 := by
      simp [actSubst, torus]
    simp only [canonX, map_mul, map_pow, aeval_C, h0, h1, mul_pow, smul_eq_C_mul,
      ← C_eq_algebraMap, mul_comm, mul_left_comm, mul_assoc]
  ext i j
  rw [rho, Matrix.of_apply, he, coordX_smul, coordX_canonX, Matrix.diagonal_apply]
  split_ifs with h
  · subst j; simp
  · simp

private lemma torus_distinct (m : ℕ) (z : ℂ) (hz : z * star z = 1)
    (hp : IsPrimitiveRoot z (2*m+1)) :
    Function.Injective (fun i : Fin (m+1) => z ^ (i : ℕ) * star z ^ (m-i)) := by
  have aux (i : Fin (m+1)) :
      (z ^ (i : ℕ) * star z ^ (m-i)) * z ^ m = z ^ (2*(i : ℕ)) := by
    have hi := i.isLt
    rw [show z ^ m = z ^ (m-(i : ℕ)) * z ^ (i : ℕ) by rw [← pow_add]; congr 1; omega]
    rw [mul_assoc, ← mul_assoc (star z ^ (m-i)), ← mul_pow, mul_comm (star z), hz, one_pow,
      one_mul, ← pow_add, two_mul]
  intro i j he
  have hpow : z ^ (2*(i : ℕ)) = z ^ (2*(j : ℕ)) := by
    rw [← aux, ← aux]
    exact congrArg (· * z ^ m) he
  have hi := i.isLt
  have hj := j.isLt
  have := hp.pow_inj (by omega) (by omega) hpow
  apply Fin.ext
  omega

private noncomputable def rotation : Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨!![(3/5), (4/5); -(4/5), (3/5)], mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩⟩
  · change (!![3/5,4/5;-(4/5),3/5] : Mat2) * (!![3/5,4/5;-(4/5),3/5] : Mat2)ᴴ = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_div₀,
        Matrix.one_apply, map_ofNat]
  · norm_num [Matrix.det_fin_two]

set_option maxHeartbeats 700000 in
private lemma coeff_linear_pow (m : ℕ) (i : Fin (m+1)) (a b : ℂ) :
    coeff (expo i (m-i) 0 0) ((C a * X 0 + C b * X 1 : Poly) ^ m) =
      a ^ (i : ℕ) * b ^ (m-i) * (m.choose i : ℂ) := by
  have h (k : ℕ) :
      (C a * X 0 : Poly)^k * (C b * X 1)^(m-k) * (m.choose k : Poly) =
        monomial (expo k (m-k) 0 0) (a^k * b^(m-k) * (m.choose k : ℂ)) := by
    have hx := X_pow_exp k (m-k) 0 0
    simp only [pow_zero, mul_one] at hx
    rw [mul_pow, mul_pow, ← C_eq_coe_nat,
      show (monomial (expo k (m - k) 0 0)) (a^k * b^(m-k) * (m.choose k : ℂ)) =
        C (a^k * b^(m-k) * (m.choose k : ℂ)) * monomial (expo k (m-k) 0 0) 1 by
        rw [C_mul_monomial, mul_one], ← hx]
    simp only [map_mul, map_pow]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [add_pow, coeff_sum, Finset.sum_eq_single (i : ℕ)]
  · rw [h, coeff_monomial, if_pos rfl]
  · intro j _ hj
    rw [h, coeff_monomial, if_neg]
    intro he
    have hh := DFunLike.congr_fun he 0
    simp only [(expo_entries _ _ _ _).1] at hh
    exact hj hh
  · exact False.elim ∘ (fun h => h (Finset.mem_range.mpr i.isLt))

private lemma rho_rotation_ne_zero (m : ℕ) (i : Fin (m+1)) : rho m rotation i 0 ≠ 0 := by
  have hcol : aeval (actSubst (↑rotation)) (canonX m 0) =
      C (((normX m 0)⁻¹ : ℝ) : ℂ) * (C (4/5) * X 0 + C (3/5) * X 1)^m := by
    simp [canonX, actSubst, rotation]
  change coordX m (aeval (actSubst (↑rotation)) (canonX m 0)) i ≠ 0
  rw [hcol]
  unfold coordX
  rw [coeff_C_mul, coeff_linear_pow]
  push_cast
  refine mul_ne_zero (normX_ne m i) (mul_ne_zero (inv_ne_zero (normX_ne m 0)) ?_)
  have hchoose : (m.choose i : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : (i : ℕ) ≤ m)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hchoose

private lemma rho_schur (m : ℕ) (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hT : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, Commute T (rho m g)) :
    ∃ a : ℂ, T = a • 1 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (2*m+1 : ℕ))
  have hz : IsPrimitiveRoot z (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  have hz' : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]
    norm_num
  have htor := (hT (torus z hz')).eq
  rw [rho_torus] at htor
  let d (i : Fin (m+1)) := z ^ (i : ℕ) * star z ^ (m-i)
  have hdiag (i j : Fin (m+1)) (hij : i ≠ j) : T i j = 0 := by
    have hh := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ => A i j) htor
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
    have hd : d j - d i ≠ 0 := sub_ne_zero.mpr fun e => hij ((torus_distinct m z hz' hz e).symm)
    have hz : T i j * (d j - d i) = 0 := by
      rw [mul_sub, mul_comm _ (d i), sub_eq_zero]
      exact hh
    exact (mul_eq_zero.mp hz).resolve_right hd
  have hTdiag : T = Matrix.diagonal (fun i => T i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, hdiag i j hij]
  refine ⟨T 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    have H := (hT rotation).eq
    conv at H => lhs; rw [hTdiag]
    conv at H => rhs; rw [hTdiag]
    have hi := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ => A i 0) H
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hi
    rw [mul_comm _ (T 0 0)] at hi
    simpa using mul_right_cancel₀ (rho_rotation_ne_zero m i) hi
  · simp [hij, hdiag i j hij]
/-! Commutators and repeated lowering on homogeneous polynomials. -/

private lemma pd_comm (i j : Fin 4) (p : Poly) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  by_cases hij : i = j
  · subst j
    rfl
  ext s
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
  rw [add_right_comm s]
  ring

private lemma coeff_X_pderiv (i : Fin 4) (p : Poly) (s : Fin 4 →₀ ℕ) :
    coeff s (X i * pderiv i p) = (s i : ℂ) * coeff s p := by
  by_cases h : s i = 0
  · rw [coeff_X_mul']
    simp [h]
  · obtain ⟨l,hl⟩ : ∃ l, s = Finsupp.single i 1 + l := by
      refine ⟨s - Finsupp.single i 1, ?_⟩
      rw [add_comm, tsub_add_cancel_of_le]
      intro j
      by_cases hej : i = j
      · subst j
        simpa using Nat.one_le_iff_ne_zero.mpr h
      · simp [Finsupp.single_eq_of_ne (Ne.symm hej)]
    rw [hl, coeff_X_mul, coeff_pderiv, add_comm (Finsupp.single i 1), Finsupp.add_apply,
      Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma eulerX {a b : ℤ} {p : Poly} (hp : Bi a b p) :
    X 0 * pderiv 0 p + X 1 * pderiv 1 p = (a : ℂ) • p := by
  ext s
  simp only [coeff_add, coeff_X_pderiv, coeff_smul, smul_eq_mul, ← add_mul]
  by_cases hn : coeff s p = 0
  · simp [hn]
  · have hd := hp hn
    rw [biWeight_expo] at hd
    obtain ⟨hd, _⟩ := Prod.mk.inj hd
    congr 1
    exact_mod_cast hd

private lemma eulerY {a b : ℤ} {p : Poly} (hp : Bi a b p) :
    X 2 * pderiv 2 p + X 3 * pderiv 3 p = (b : ℂ) • p := by
  ext s
  simp only [coeff_add, coeff_X_pderiv, coeff_smul, smul_eq_mul, ← add_mul]
  by_cases hn : coeff s p = 0
  · simp [hn]
  · have hd := hp hn
    rw [biWeight_expo] at hd
    obtain ⟨_, hd⟩ := Prod.mk.inj hd
    congr 1
    exact_mod_cast hd

private lemma deltaXY_eval (p : Poly) : deltaXY p = X 0 * pderiv 2 p + X 1 * pderiv 3 p := rfl
private lemma deltaYX_eval (p : Poly) : deltaYX p = X 2 * pderiv 0 p + X 3 * pderiv 1 p := rfl
private lemma gammaXY_eval (p : Poly) : gammaXY p = (X 0 * X 3 - X 2 * X 1) * p := rfl
private lemma omegaXY_eval (p : Poly) : omegaXY p = pderiv 0 (pderiv 3 p) - pderiv 1 (pderiv 2 p) := rfl

set_option maxHeartbeats 1000000 in
private lemma delta_bracket {a b : ℤ} {p : Poly} (hp : Bi a b p) :
    deltaXY (deltaYX p) = deltaYX (deltaXY p) + ((a : ℂ) - b) • p := by
  have he : ((a : ℂ) - b) • p = (X 0 * pderiv 0 p + X 1 * pderiv 1 p) -
      (X 2 * pderiv 2 p + X 3 * pderiv 3 p) := by
    rw [eulerX hp, eulerY hp, sub_smul]
  rw [he]
  simp only [deltaXY_eval, deltaYX_eval, map_add, pderiv_mul, pderiv_X, Pi.single_apply,
    Fin.reduceEq, if_true, if_false, zero_mul, one_mul, zero_add]
  rw [pd_comm 2 0, pd_comm 2 1, pd_comm 3 0, pd_comm 3 1]
  ring

set_option maxHeartbeats 1500000 in
private lemma omega_bracket {a b : ℤ} {p : Poly} (hp : Bi a b p) :
    omegaXY (gammaXY p) = gammaXY (omegaXY p) + ((a : ℂ) + b + 2) • p := by
  have he : ((a : ℂ) + b + 2) • p = (X 0 * pderiv 0 p + X 1 * pderiv 1 p) +
      (X 2 * pderiv 2 p + X 3 * pderiv 3 p) + (p + p) := by
    rw [eulerX hp, eulerY hp, add_smul, add_smul, two_smul]
  rw [he]
  simp only [omegaXY_eval, gammaXY_eval, pderiv_mul, map_sub, map_add, pderiv_X,
    Pi.single_apply, Fin.reduceEq, if_true, if_false, zero_mul, one_mul, mul_zero, mul_one,
    zero_add, add_zero, zero_sub, sub_zero, map_neg, neg_mul]
  ring

set_option maxHeartbeats 1500000 in
private lemma omega_delta (p : Poly) : omegaXY (deltaYX p) = deltaYX (omegaXY p) := by
  simp only [omegaXY_eval, deltaYX_eval, map_sub, map_add, pderiv_mul, pderiv_X,
    Pi.single_apply, Fin.reduceEq, if_true, if_false, zero_mul, one_mul, zero_add]
  rw [pd_comm 1 0 p]
  have commute₀ (i j : Fin 4) : pderiv i (pderiv j (pderiv 0 p)) =
      pderiv 0 (pderiv i (pderiv j p)) := by rw [pd_comm j 0 p, pd_comm i 0]
  have commute₁ (i j : Fin 4) : pderiv i (pderiv j (pderiv 1 p)) =
      pderiv 1 (pderiv i (pderiv j p)) := by rw [pd_comm j 1 p, pd_comm i 1]
  simp only [commute₀, commute₁]
  ring

private lemma pderiv_y_zero (i : Fin 4) (hi : biWeight i = (0, 1))
    {a : ℤ} {p : Poly} (hp : Bi a 0 p) : pderiv i p = 0 := by
  have hd : ((a,-1) : ℤ × ℤ) + biWeight i = (a,0) := by simp [hi]
  apply (hp.pderiv hd).eq_zero_of_no_monomials
  intro s he
  rw [biWeight_expo] at he
  have h₂ := congrArg Prod.snd he
  dsimp at h₂
  omega

private lemma deltaXY_bi_zero {a : ℤ} {p : Poly} (hp : Bi a 0 p) : deltaXY p = 0 := by
  simp [deltaXY_eval, pderiv_y_zero 2 rfl hp, pderiv_y_zero 3 rfl hp]

private lemma omega_bi_zero {a : ℤ} {p : Poly} (hp : Bi a 0 p) : omegaXY p = 0 := by
  simp [omegaXY_eval, pderiv_y_zero 2 rfl hp, pderiv_y_zero 3 rfl hp]

private lemma omega_delta_pow_zero {a : ℤ} {p : Poly} (hp : Bi a 0 p) (k : ℕ) :
    omegaXY ((deltaYX ^ k) p) = 0 := by
  rw [comm_apply_pow omegaXY deltaYX omega_delta, omega_bi_zero hp, map_zero]

private lemma delta_lower {a : ℤ} {p : Poly} (hp : Bi a 0 p) (k : ℕ) :
    deltaXY ((deltaYX ^ (k+1)) p) = ((k + 1 : ℂ) * ((a : ℂ) - k)) • (deltaYX ^ k) p := by
  induction k with
  | zero =>
    simp [delta_bracket hp, deltaXY_bi_zero hp]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, delta_bracket (deltaYX_pow_bi hp (k+1)), ih, map_smul]
    rw [← Module.End.mul_apply deltaYX, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

private lemma omega_lower {a b : ℤ} {p : Poly} (hp : Bi a b p) (h0 : omegaXY p = 0) (k : ℕ) :
    omegaXY ((gammaXY ^ (k+1)) p) = ((k + 1 : ℂ) * ((a : ℂ) + b + k + 2)) • (gammaXY ^ k) p := by
  induction k with
  | zero => simp [omega_bracket hp, h0]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, omega_bracket (gammaXY_pow_bi hp (k+1)), ih, map_smul]
    rw [← Module.End.mul_apply gammaXY, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring
/-! The factorial-weighted inner product and its adjoint identities. -/

private noncomputable def factorialWeight (s : Fin 4 →₀ ℕ) : ℂ := ∏ i, (s i).factorial

private lemma factorialWeight_succ (s : Fin 4 →₀ ℕ) (i : Fin 4) :
    factorialWeight (s + Finsupp.single i 1) = ((s i : ℂ) + 1) * factorialWeight s := by
  classical
  unfold factorialWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ((s j).factorial : ℂ)) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

private noncomputable def fischer (p q : Poly) : ℂ :=
  (AddMonoidAlgebra.coeff p).sum fun s a => star a * coeff s q * factorialWeight s

private lemma fischer_monomial (s : Fin 4 →₀ ℕ) (a : ℂ) (q : Poly) :
    fischer (monomial s a) q = star a * coeff s q * factorialWeight s := by
  exact sum_monomial_eq (by simp)

private lemma fischer_add_left (p q r : Poly) : fischer (p + q) r = fischer p r + fischer q r := by
  unfold fischer
  change (AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q).sum _ = _
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by simp [add_mul])

private lemma fischer_add_right (p q r : Poly) : fischer p (q + r) = fischer p q + fischer p r := by
  simp only [fischer, coeff_add, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]

private lemma fischer_smul_left (a : ℂ) (p q : Poly) : fischer (a • p) q = star a * fischer p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial s b => rw [smul_monomial, fischer_monomial, fischer_monomial]; simp [mul_assoc]
  | add p p' hp hp' => simp [smul_add, fischer_add_left, hp, hp', mul_add]

private lemma fischer_smul_right (a : ℂ) (p q : Poly) : fischer p (a • q) = a * fischer p q := by
  simp only [fischer, Finsupp.sum, coeff_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma fischer_star (p q : Poly) : star (fischer p q) = fischer q p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | monomial t b =>
      rw [fischer_monomial, fischer_monomial, coeff_monomial, coeff_monomial]
      by_cases h : s = t
      · subst t
        simp [factorialWeight, star_mul, mul_comm]
      · simp [h, Ne.symm h]
    | add x y hx hy => simp [fischer_add_right, fischer_add_left, hx, hy]
  | add p p' hp hp' => simp [fischer_add_right, fischer_add_left, hp, hp']

private lemma fischer_X_left (i : Fin 4) (p q : Poly) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [← pow_one (X i : Poly), ← monomial_single_add, fischer_monomial, fischer_monomial,
      add_comm (Finsupp.single i 1), coeff_pderiv, factorialWeight_succ]
    ring
  | add p p' hp hp' => simp [mul_add, fischer_add_left, hp, hp']

private lemma fischer_X_right (i : Fin 4) (p q : Poly) :
    fischer p (X i * q) = fischer (pderiv i p) q := by
  rw [← fischer_star (X i * q), fischer_X_left, fischer_star]

private lemma fischer_sub_left (p q r : Poly) : fischer (p - q) r = fischer p r - fischer q r := by
  simp only [sub_eq_add_neg, fischer_add_left, ← neg_one_smul ℂ q, fischer_smul_left,
    star_neg, star_one, neg_mul, one_mul]

private lemma fischer_sub_right (p q r : Poly) : fischer p (q - r) = fischer p q - fischer p r := by
  simp only [sub_eq_add_neg, fischer_add_right, ← neg_one_smul ℂ r, fischer_smul_right,
    neg_mul, one_mul]

private lemma fischer_gamma (p q : Poly) : fischer (gammaXY p) q = fischer p (omegaXY q) := by
  simp only [gammaXY_eval, omegaXY_eval, sub_mul, mul_assoc, fischer_sub_left, fischer_X_left,
    fischer_sub_right]
  rw [pd_comm 3 0, pd_comm 1 2]

private lemma fischer_delta (p q : Poly) : fischer (deltaYX p) q = fischer p (deltaXY q) := by
  simp only [deltaYX_eval, deltaXY_eval, fischer_add_left, fischer_X_left, fischer_add_right,
    fischer_X_right]

private lemma fischer_delta_pow (k : ℕ) (p q : Poly) :
    fischer ((deltaYX ^ k) p) q = fischer p ((deltaXY ^ k) q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [pow_succ' deltaYX, pow_succ deltaXY, Module.End.mul_apply,
      Module.End.mul_apply, fischer_delta, ih]

private lemma fischer_gamma_pow (k : ℕ) (p q : Poly) :
    fischer ((gammaXY ^ k) p) q = fischer p ((omegaXY ^ k) q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [pow_succ' gammaXY, pow_succ omegaXY, Module.End.mul_apply,
      Module.End.mul_apply, fischer_gamma, ih]

private lemma factorial_expo (a b c d : ℕ) :
    factorialWeight (expo a b c d) = (a.factorial : ℂ) * b.factorial * c.factorial * d.factorial := by
  obtain ⟨h0,h1,h2,h3⟩ := expo_entries a b c d
  simp [factorialWeight, Fin.prod_univ_four, h0,h1,h2,h3, mul_assoc]

private lemma normX_sq (m i : ℕ) : (normX m i : ℂ) ^ 2 = (i.factorial : ℂ) * (m-i).factorial := by
  have h : (normX m i) ^ 2 = (i.factorial : ℝ) * (m-i).factorial := by
    unfold normX
    rw [Real.sq_sqrt (by positivity), Nat.cast_mul]
  exact_mod_cast h

private lemma fischer_canonXY (m n : ℕ) (i : Fin (m + 1) × Fin (n + 1)) (p : Poly) :
    fischer (canonXY m n i.1 i.2) p = coordXY m n p i := by
  have hw : factorialWeight (expo i.1 (m-i.1) i.2 (n-i.2)) =
      (normX m i.1 : ℂ) ^ 2 * (normX n i.2 : ℂ) ^ 2 := by
    rw [factorial_expo, normX_sq, normX_sq]
    ring
  simp only [canonXY_monomial, fischer_monomial, hw, star_inv₀,
    star_mul, Complex.star_def, Complex.conj_ofReal, coordXY, Complex.ofReal_mul]
  have ha := normX_ne m i.1
  have hb := normX_ne n i.2
  field_simp

private lemma fischer_canonX (m : ℕ) (i : Fin (m + 1)) (p : Poly) :
    fischer (canonX m i) p = coordX m p i := by
  simpa only [canonXY_zero_right, coordXY_zero_right] using fischer_canonXY m 0 (i,0) p

private lemma fischer_as_dot {m n : ℕ} {p : Poly} (q : Poly) (hp : Bi m n p) :
    fischer p q = ∑ i : Fin (m + 1) × Fin (n + 1), star (coordXY m n p i) * coordXY m n q i := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → Poly) :
      fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [fischer]
    | insert i s hi ih => simp [Finset.sum_insert hi, fischer_add_left, ih]
  conv_lhs => rw [← reconstructXY hp, hsum]
  simp only [fischer_smul_left, fischer_canonXY]
/-! A closed form for the recursively defined normalization coefficient. -/

private noncomputable def cClosed (a b h : ℕ) : ℝ :=
  (a.factorial : ℝ) * (a + b + 1) /
    ((b.factorial : ℝ) * h.factorial * (a + b + h + 1).factorial)

private lemma cClosed_pos (a b h : ℕ) : 0 < cClosed a b h := by
  unfold cClosed
  positivity

private lemma cClosed_next_h (a b h : ℕ) :
    cClosed a b h = ((h : ℝ) + 1) * (a + b + h + 2) * cClosed a b (h + 1) := by
  have he : a + b + (h + 1) + 1 = (a + b + h + 1) + 1 := by omega
  unfold cClosed
  rw [he, Nat.factorial_succ (a + b + h + 1), Nat.factorial_succ h]
  push_cast
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hh : (h.factorial : ℝ) ≠ 0 := by positivity
  have hd : ((a + b + h + 1).factorial : ℝ) ≠ 0 := by positivity
  have hs : (↑h + 1 : ℝ) ≠ 0 := by positivity
  have ht : (↑a + ↑b + ↑h + 1 + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma cClosed_shift (a b h : ℕ) :
    cClosed (a + 1) b h = ((a : ℝ) + 1) * (b + 1) * cClosed a (b + 1) h := by
  have he : a + 1 + b + h + 1 = a + (b + 1) + h + 1 := by omega
  unfold cClosed
  rw [he, Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hh : (h.factorial : ℝ) ≠ 0 := by positivity
  have hd : ((a + (b + 1) + h + 1).factorial : ℝ) ≠ 0 := by positivity
  have hs : (↑b + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma c_eq_closed (a b h : ℕ) : c (a + h) (b + h) h = cClosed a b h := by
  suffices hmain : ∀ n a b h : ℕ, b + h = n → c (a+h) (b+h) h = cClosed a b h by
    exact hmain (b+h) a b h rfl
  intro n
  induction n with
  | zero =>
    intro a b h hn
    obtain rfl : b = 0 := by omega
    obtain rfl : h = 0 := by omega
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have hs : (↑a + 1 : ℝ) ≠ 0 := by positivity
    simp [c, cClosed, Nat.factorial_succ, Nat.cast_add, div_self (mul_ne_zero ha hs), mul_comm]
  | succ n ih =>
    intro a b h hn
    cases h with
    | zero =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      have hn' : b + 0 = n := by omega
      have hi := ih (a+1) b 0 hn'
      simp only [Nat.add_zero, c, if_true] at hi ⊢
      rw [hi, cClosed_shift]
      have ha : (↑a + 1 : ℝ) ≠ 0 := by positivity
      have hb : (↑b + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    | succ h =>
      have he : a + (h + 1) - 1 = a + h := by omega
      have hn' : b + h = n := by omega
      rw [show b + (h + 1) = (b + h) + 1 by omega, c, he]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [ih a b h hn', cClosed_next_h]
      cases b with
      | zero =>
        simp only [Nat.zero_add, lt_self_iff_false, if_false, if_true]
        push_cast
        have ha : (↑a + (↑h + 1) + 1 : ℝ) ≠ 0 := by positivity
        have hh : (↑h + 1 : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      | succ b =>
        have hh : h + 1 < b + 1 + h + 1 := by omega
        have ih' := ih (a+1) b (h+1) (by omega)
        rw [if_pos hh]
        rw [show a + (h + 1) + 1 = a + 1 + (h + 1) by omega,
          show b + 1 + h = b + (h + 1) by omega, ih', cClosed_shift]
        push_cast
        have ha : (↑a + (↑h + 1) + 1 : ℝ) ≠ 0 := by positivity
        have hb : (↑b + (↑h + 1) + 1 : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-! The norms and cross inner products of the polynomial embeddings. -/

private lemma omega_gamma_factor {r k h : ℕ} {p : Poly} (hp : Bi (r-k) k p)
    (hzero : omegaXY p = 0) :
    (omegaXY ^ h) ((gammaXY ^ h) p) =
      ((h.factorial : ℂ) * (r + h + 1).factorial / (r + 1).factorial) • p := by
  have hd : ((r+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r+1)
  induction h with
  | zero => simp [hd]
  | succ h ih =>
    rw [pow_succ omegaXY, Module.End.mul_apply, omega_lower hp hzero, map_smul, ih, smul_smul]
    congr 1
    have he : r + (h+1) + 1 = (r+h+1) + 1 := by omega
    rw [he, Nat.factorial_succ (r+h+1), Nat.factorial_succ h]
    push_cast
    field_simp
    ring

private lemma delta_factor {r : ℕ} {p : Poly} (hp : Bi r 0 p) (k : ℕ) (hk : k ≤ r) :
    (deltaXY ^ k) ((deltaYX ^ k) p) =
      ((k.factorial : ℂ) * r.factorial / (r-k).factorial) • p := by
  induction k with
  | zero =>
    have hd : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    simp [hd]
  | succ k ih =>
    rw [pow_succ deltaXY, Module.End.mul_apply, delta_lower hp, map_smul, ih (by omega), smul_smul]
    congr 1
    have he : r-k = (r-(k+1))+1 := by omega
    rw [he, Nat.factorial_succ (r-(k+1)), Nat.factorial_succ k]
    have hd : ((r-(k+1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r-(k+1))
    have hd' : ((r-(k+1) : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r-(k+1))
    have he' : ((r : ℂ) - (k : ℂ)) = ((r-(k+1) : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_sub (show k ≤ r by omega), he, Nat.cast_add, Nat.cast_one]
    push_cast
    rw [he']
    field_simp

private lemma fischer_embed_same (a b h : ℕ) {p q : Poly} (hq : Bi (↑(a+b) : ℤ) 0 q) :
    fischer (embedPoly (a+h) (b+h) h p) (embedPoly (a+h) (b+h) h q) = fischer p q := by
  simp only [embedPoly, LinearMap.smul_apply, Module.End.mul_apply, Nat.add_sub_cancel,
    fischer_smul_left, fischer_smul_right, Complex.star_def, Complex.conj_ofReal,
    fischer_gamma_pow]
  have hbi : Bi a b ((deltaYX ^ b) q) := by
    have := deltaYX_pow_bi hq b
    push_cast at this
    simpa using this
  rw [omega_gamma_factor (r := a+b) (k := b) (by
      simpa using hbi) (omega_delta_pow_zero hq b),
    fischer_smul_right, fischer_delta_pow, delta_factor hq b (by omega), fischer_smul_right]
  simp only [Nat.add_sub_cancel]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_two]
  have hc : 0 ≤ c (a+h) (b+h) h := by rw [c_eq_closed]; exact (cClosed_pos ..).le
  rw [← Complex.ofReal_pow, Real.sq_sqrt hc, c_eq_closed]
  unfold cClosed
  push_cast
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hh : (h.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  have hr : ((a+b).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b)
  have hrd : ((a+b+h+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b+h+1)
  have he : ((a+b+1).factorial : ℂ) = ((a : ℂ) + b + 1) * (a+b).factorial := by
    rw [Nat.factorial_succ]; push_cast; rfl
  rw [he]
  have hs : (↑a + ↑b + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a+b)
  field_simp

private lemma fischer_embed_ne {m n h j : ℕ} (hne : h ≠ j) {p q : Poly} (hp : Bi (↑(m+n-2*h) : ℤ) 0 p)
    (hq : Bi (↑(m+n-2*j) : ℤ) 0 q) :
    fischer (embedPoly m n h p) (embedPoly m n j q) = 0 := by
  have zeroIfGt {h j : ℕ} (hgt : j < h) {p q : Poly}
      (hq : Bi (↑(m+n-2*j) : ℤ) 0 q) :
      fischer (embedPoly m n h p) (embedPoly m n j q) = 0 := by
    simp only [embedPoly, LinearMap.smul_apply, Module.End.mul_apply, fischer_smul_left,
      fischer_smul_right, fischer_gamma_pow]
    have hbi := deltaYX_pow_bi hq (n-j)
    let r := m+n-2*j
    let k := n-j
    have hbi' : Bi ((r : ℤ) - k) k ((deltaYX ^ k) q) := by simpa only [zero_add] using hbi
    have h0 := omega_delta_pow_zero hq (n-j)
    have hz : (omegaXY ^ h) ((gammaXY ^ j) ((deltaYX ^ (n-j)) q)) = 0 := by
      rw [show h = (h-j-1)+1+j by omega, pow_add, Module.End.mul_apply,
        omega_gamma_factor hbi' h0, map_smul, pow_succ, Module.End.mul_apply, h0, map_zero, smul_zero]
    rw [hz]
    simp [fischer]
  rcases lt_or_gt_of_ne hne with hl | hg
  · rw [← fischer_star, zeroIfGt hl hp, star_zero]
  · exact zeroIfGt hg hq
/-! Orthogonality and completeness in matrix coordinates. -/

private lemma alpha_isometry (m n h : ℕ) (hh : h ≤ min m n) :
    (alpha (m+n-2*h) m n h)ᴴ * alpha (m+n-2*h) m n h = 1 := by
  have hm : h ≤ m := le_trans hh (min_le_left ..)
  have hn : h ≤ n := le_trans hh (min_le_right ..)
  let r := m+n-2*h
  have hr : r + 2*h = m+n := by dsimp [r]; omega
  ext i j
  change ((alpha r m n h)ᴴ * alpha r m n h) i j = _
  rw [Matrix.mul_apply]
  change (∑ k, star (coordXY m n (embedPoly m n h (canonX r i)) k) *
    coordXY m n (embedPoly m n h (canonX r j)) k) = _
  rw [← fischer_as_dot _ (embedPoly_bi hr hm hn (canonX_bi r i))]
  have he := fischer_embed_same (m-h) (n-h) h (p := canonX r i) (q := canonX r j)
  rw [show m-h+h = m by omega, show n-h+h = n by omega,
    show m-h+(n-h) = r by omega] at he
  rw [he (canonX_bi r j), fischer_canonX, coordX_canonX, Matrix.one_apply]

private lemma alpha_orthogonal (m n h j : ℕ) (hh : h ≤ min m n) (_hj : j ≤ min m n) (hne : h ≠ j) :
    (alpha (m+n-2*h) m n h)ᴴ * alpha (m+n-2*j) m n j = 0 := by
  have hm : h ≤ m := le_trans hh (min_le_left ..)
  have hn : h ≤ n := le_trans hh (min_le_right ..)
  ext i k
  rw [Matrix.mul_apply]
  change (∑ l, star (coordXY m n (embedPoly m n h (canonX (m+n-2*h) i)) l) *
    coordXY m n (embedPoly m n j (canonX (m+n-2*j) k)) l) = 0
  rw [← fischer_as_dot _ (embedPoly_bi (by omega) hm hn (canonX_bi _ i)),
    fischer_embed_ne hne (canonX_bi _ i) (canonX_bi _ k)]

private abbrev SummandIndex (m n : ℕ) := Σ h : Fin (min m n + 1), Fin (m+n-2*(h : ℕ)+1)
private abbrev TensorIndex (m n : ℕ) := Fin (m+1) × Fin (n+1)
private noncomputable abbrev E (m n h : ℕ) := eta (m+n-2*h) m n h

private lemma card_summands (m n : ℕ) : Fintype.card (TensorIndex m n) = Fintype.card (SummandIndex m n) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, Finset.sum_fin_eq_sum_range]
  set k := min m n
  rw [Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.mp hi))]
  have hpoint (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (m+n-2*i+1) + 2*i = m+n+1 := by
    have hi := Finset.mem_range.mp hi
    have hm : k ≤ m := min_le_left ..
    have hn : k ≤ n := min_le_right ..
    omega
  have hs := Finset.sum_congr (rfl : Finset.range (k+1) = Finset.range (k+1)) hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_comm 2, Finset.sum_range_id_mul_two] at hs
  have hk : (k+1)-1 = k := by omega
  rw [hk] at hs
  rcases le_total m n with h | h
  · have hk' : k = m := min_eq_left h
    rw [hk'] at hs ⊢
    nlinarith
  · have hk' : k = n := min_eq_right h
    rw [hk'] at hs ⊢
    nlinarith

private lemma eta_sum (m n : ℕ) : ∑ h ∈ Finset.range (min m n + 1), q m n h = 1 := by
  classical
  let A : Matrix (TensorIndex m n) (SummandIndex m n) ℂ := Matrix.of fun ij k => E m n k.1 ij k.2
  have hA : Aᴴ * A = 1 := by
    ext ⟨h,i⟩ ⟨j,k⟩
    by_cases H : h = j
    · subst j
      have hs := eta_adjoint_mul_of_alpha (m+n-2*h) m n h (m+n-2*h) h
      rw [alpha_isometry m n h (by have := h.isLt; omega)] at hs
      have he := congrArg (fun M : Matrix _ _ ℂ => M i k) hs
      simp only [Matrix.one_apply] at he ⊢
      simpa [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Sigma.mk.inj_iff] using he
    · have hs := eta_adjoint_mul_of_alpha (m+n-2*h) m n h (m+n-2*j) j
      have hh := h.isLt
      have hj := j.isLt
      rw [alpha_orthogonal m n h j (by omega) (by omega) (fun e => H (Fin.ext e))] at hs
      have he := congrArg (fun M : Matrix _ _ ℂ => M i k) hs
      have hne : (⟨h,i⟩ : SummandIndex m n) ≠ ⟨j,k⟩ := fun e => H (congrArg Sigma.fst e)
      simpa [A, Matrix.one_apply, hne, Matrix.mul_apply, Matrix.conjTranspose_apply] using he
  have hAA : A * Aᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ (card_summands m n)).mpr hA
  have hs : (∑ h : Fin (min m n + 1), q m n h) = A * Aᴴ := by
    ext ij kl
    simp [A, q, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma]
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.mp hi))] at hs
  exact hs.trans hAA

private lemma eta_equivariant (m n h : ℕ) (hh : h ≤ min m n) (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (rho m g ⊗ₖ rhoConj n g) * E m n h = E m n h * rho (m+n-2*h) g := by
  have hm : h ≤ m := le_trans hh (min_le_left ..)
  have hn : h ≤ n := le_trans hh (min_le_right ..)
  exact eta_equivariant_of_alpha g (J_intertwines n g) (alpha_equivariant (by omega) hm hn g)

private lemma eta_isometry (m n h : ℕ) (hh : h ≤ min m n) : (E m n h)ᴴ * E m n h = 1 := by
  rw [eta_adjoint_mul_of_alpha, alpha_isometry m n h hh]

private lemma eta_orthogonal (m n h j : ℕ) (hh : h ≤ min m n) (hj : j ≤ min m n) (hne : h ≠ j) :
    (E m n h)ᴴ * E m n j = 0 := by
  rw [eta_adjoint_mul_of_alpha, alpha_orthogonal m n h j hh hj hne]

private lemma eta_adjoint_equivariant (m n h : ℕ) (hh : h ≤ min m n)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (E m n h)ᴴ * (rho m g ⊗ₖ rhoConj n g) = rho (m+n-2*h) g * (E m n h)ᴴ := by
  let U := rho m g ⊗ₖ rhoConj n g
  let S := Finset.range (min m n + 1)
  rw [show (E m n h)ᴴ * U = ((E m n h)ᴴ * U) * ∑ j ∈ S, q m n j by
    rw [show (∑ j ∈ S, q m n j) = 1 from eta_sum m n, Matrix.mul_one], Matrix.mul_sum]
  rw [Finset.sum_eq_single h]
  · simp only [q]
    calc
      (E m n h)ᴴ * U * (E m n h * (E m n h)ᴴ) =
          (E m n h)ᴴ * (U * E m n h) * (E m n h)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [eta_equivariant m n h hh g, ← Matrix.mul_assoc ((E m n h)ᴴ),
          eta_isometry m n h hh, Matrix.one_mul]
  · intro j hj hjne
    have hj' : j ≤ min m n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    change (E m n h)ᴴ * U * (E m n j * (E m n j)ᴴ) = 0
    rw [← Matrix.mul_assoc _ (E m n j), Matrix.mul_assoc _ U, eta_equivariant m n j hj' g,
      ← Matrix.mul_assoc ((E m n h)ᴴ), eta_orthogonal m n h j hh hj' hjne.symm, Matrix.zero_mul,
      Matrix.zero_mul]
  · exact fun hnot => (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))).elim

private lemma q_compress_scalar (m n h : ℕ) (hh : h ≤ min m n) (T : Matrix (TensorIndex m n) (TensorIndex m n) ℂ)
    (hT : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, Commute T (rho m g ⊗ₖ rhoConj n g)) :
    ∃ μ : ℂ, q m n h * T * q m n h = μ • q m n h := by
  let A := E m n h
  have hc (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Commute (Aᴴ * T * A) (rho (m+n-2*h) g) := by
    change Aᴴ * T * A * rho (m+n-2*h) g = rho (m+n-2*h) g * (Aᴴ * T * A)
    calc
      _ = Aᴴ * T * ((rho m g ⊗ₖ rhoConj n g) * A) := by
        rw [Matrix.mul_assoc _ A, eta_equivariant m n h hh g]
      _ = Aᴴ * ((rho m g ⊗ₖ rhoConj n g) * T) * A := by
        conv_lhs => rw [Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc T, (hT g).eq]
        exact (Matrix.mul_assoc Aᴴ _ A).symm
      _ = _ := by
        rw [← Matrix.mul_assoc Aᴴ, eta_adjoint_equivariant m n h hh g]
        simp only [Matrix.mul_assoc, A]
  obtain ⟨μ,hμ⟩ := rho_schur (m+n-2*h) _ hc
  refine ⟨μ, ?_⟩
  change A * Aᴴ * T * (A * Aᴴ) = μ • (A * Aᴴ)
  calc
    _ = A * (Aᴴ * T * A) * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hμ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

end SU2Eposic.Extreme

open SU2Eposic.Extreme
open scoped Matrix Kronecker

theorem solution (m n : ℕ) :
    (∀ h : ℕ, h ≤ min m n →
      (eta (m + n - 2 * h) m n h)ᴴ * eta (m + n - 2 * h) m n h = 1 ∧
      (∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (rho m g ⊗ₖ rhoConj n g) * eta (m + n - 2 * h) m n h =
          eta (m + n - 2 * h) m n h * rho (m + n - 2 * h) g) ∧
      (q m n h)ᴴ = q m n h ∧
      q m n h * q m n h = q m n h ∧
      (∀ T : Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ,
        (∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, Commute T (rho m g ⊗ₖ rhoConj n g)) →
          ∃ μ : ℂ, q m n h * T * q m n h = μ • q m n h)) ∧
    (∀ h h' : ℕ, h ≤ min m n → h' ≤ min m n → h ≠ h' → q m n h * q m n h' = 0) ∧
    ∑ h ∈ Finset.range (min m n + 1), q m n h = 1 := by
  refine ⟨?_, ?_, eta_sum m n⟩
  · intro h hh
    exact ⟨eta_isometry m n h hh, eta_equivariant m n h hh, q_selfAdjoint m n h,
      q_idempotent_of_eta m n h (eta_isometry m n h hh), q_compress_scalar m n h hh⟩
  · intro h j hh hj hne
    exact q_mul_eq_zero_of_eta m n h j (eta_orthogonal m n h j hh hj hne)
