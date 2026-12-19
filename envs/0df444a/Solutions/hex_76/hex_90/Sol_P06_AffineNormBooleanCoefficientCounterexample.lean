-- Prove2me | solution 1 for P06_AffineNormBooleanCoefficientCounterexample
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:33:13.854658+00:00
-- url     : https://prove2.me/submissions/a90757b2-ed3b-44ff-b64b-0085f888dce0

import Definitions.hex_67.hex_68.Def_P06_AffineNormBooleanModel
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace P06SquarefreeCoefficient
variable {R : Type} [CommRing R]
def fiberCount {n : Nat} (f : Fin n → Fin n) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin n => f i = j).card

def multiplicityIndex {n : Nat} (f : Fin n → Fin n) : Fin n →₀ Nat :=
  Finsupp.indicator Finset.univ (fun j _ => fiberCount f j)

theorem multiplicityIndex_eq_full_iff_bijective {n : Nat} (f : Fin n → Fin n) :
    multiplicityIndex f = fullMultiIndex n ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    have hcount : ∀ j, fiberCount f j = 1 := by
      intro j
      have hj := (Finsupp.ext_iff.mp h) j
      simpa [multiplicityIndex, fullMultiIndex] using hj
    constructor
    · intro a b hab
      have hcard := hcount (f a)
      have hfa : a ∈ Finset.univ.filter (fun i : Fin n => f i = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hfb : b ∈ Finset.univ.filter (fun i : Fin n => f i = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
      have hsingle := Finset.card_eq_one.mp hcard
      rcases hsingle with ⟨x, hx⟩
      rw [hx] at hfa hfb
      exact (Finset.mem_singleton.mp hfa).trans (Finset.mem_singleton.mp hfb).symm
    · intro j
      have hpos : 0 < (Finset.univ.filter fun i : Fin n => f i = j).card := by
        change 0 < fiberCount f j
        rw [hcount j]
        decide
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · intro hbij
    ext j
    obtain ⟨i, hi⟩ := hbij.2 j
    have hfilter : Finset.univ.filter (fun k : Fin n => f k = j) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact hbij.1 (h.trans hi.symm)
      · intro h
        subst k
        exact hi
    simp [multiplicityIndex, fullMultiIndex, fiberCount, hfilter]

def bijectiveFunctionsEquivPerm {n : Nat} :
    {f : Fin n → Fin n // Function.Bijective f} ≃ Equiv.Perm (Fin n) where
  toFun f := (Equiv.ofBijective f.1 f.2).symm
  invFun σ := ⟨σ.symm, σ.symm.bijective⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp
  right_inv σ := by
    apply Equiv.ext
    intro i
    simp

theorem perm_sign_smul_eq {n : Nat} (hchar : ∀ a : R, a + a = 0)
    (σ : Equiv.Perm (Fin n)) (a : R) : Equiv.Perm.sign σ • a = a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]
    simp
  · have hneg : -a = a := by
      calc
        -a = -a + (a + a) := by rw [hchar a]; simp
        _ = a := by ring
    rw [h]
    simp [hneg]

end P06SquarefreeCoefficient

namespace P06MooreBasis

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Forget linearity while retaining the ambient `E`-linear structure. -/
def linearMapAsFunction : (E →ₗ[K] E) →ₗ[E] (E → E) where
  toFun f := f
  map_add' f g := by funext x; rfl
  map_smul' a f := by funext x; rfl

/-- Evaluation on a `K`-basis is an `E`-linear injection. -/
def evaluateOnBasis {ι : Type*} (b : Module.Basis ι K E) :
    (E →ₗ[K] E) →ₗ[E] (ι → E) where
  toFun f i := f (b i)
  map_add' f g := by funext i; rfl
  map_smul' a f := by funext i; rfl

theorem evaluateOnBasis_injective {ι : Type*} (b : Module.Basis ι K E) :
    Function.Injective (evaluateOnBasis b) := by
  intro f g h
  apply b.ext
  intro i
  exact congrFun h i

/-- Values of distinct algebra homomorphisms on a basis form an invertible
matrix. The proof uses Dedekind independence of multiplicative characters. -/
theorem algHomBasisMatrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K E) (φ : ι → (E →ₐ[K] E))
    (hφ : Function.Injective φ) :
    (Matrix.of fun i j : ι => φ i (b j)).det ≠ 0 := by
  let χ : ι → (E →* E) := fun i => (φ i).toRingHom.toMonoidHom
  have hχ : Function.Injective χ := by
    intro i j h
    apply hφ
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun h x
  have hfunctions : LinearIndependent E (fun i : ι => (χ i : E → E)) :=
    (linearIndependent_monoidHom E E).comp χ hχ
  have hlinear : LinearIndependent E (fun i : ι => (φ i).toLinearMap) := by
    apply LinearIndependent.of_comp (linearMapAsFunction (K := K) (E := E))
    simpa [linearMapAsFunction, Function.comp_def, χ] using hfunctions
  have hrows : LinearIndependent E (fun i j : ι => φ i (b j)) := by
    have h := hlinear.map' (evaluateOnBasis b)
      (LinearMap.ker_eq_bot.mpr (evaluateOnBasis_injective b))
    simpa [evaluateOnBasis, Function.comp_def] using h
  have hu : IsUnit (Matrix.of fun i j : ι => φ i (b j)) := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    change LinearIndependent E (fun i j : ι => φ i (b j))
    exact hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

end P06MooreBasis

namespace P06AffineCoefficient

open P06SquarefreeCoefficient

variable {R : Type} [CommRing R]
def positiveMultiplicityIndex {n : Nat} (f : Fin (n + 1) → Fin (n + 1)) : Fin n →₀ Nat :=
  Finsupp.indicator Finset.univ (fun j _ => fiberCount f j.succ)

lemma all_fiberCount_sum {n : Nat} (f : Fin (n + 1) → Fin (n + 1)) :
    (∑ j : Fin (n + 1), fiberCount f j) = n + 1 := by
  classical
  simpa [fiberCount] using
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f)

theorem positiveMultiplicityIndex_eq_full_iff_bijective {n : Nat}
    (f : Fin (n + 1) → Fin (n + 1)) :
    positiveMultiplicityIndex f = fullMultiIndex n ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    have hpos : ∀ j : Fin n, fiberCount f j.succ = 1 := by
      intro j
      have hj := (Finsupp.ext_iff.mp h) j
      simpa [positiveMultiplicityIndex, fullMultiIndex] using hj
    have hsum := all_fiberCount_sum f
    rw [Fin.sum_univ_succ] at hsum
    have htail : (∑ j : Fin n, fiberCount f j.succ) = n := by simp [hpos]
    have hzero : fiberCount f 0 = 1 := by omega
    apply (multiplicityIndex_eq_full_iff_bijective f).mp
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [multiplicityIndex, fullMultiIndex, hzero]
    · simp [multiplicityIndex, fullMultiIndex, hpos]
  · intro hbij
    have hfull := (multiplicityIndex_eq_full_iff_bijective f).mpr hbij
    ext j
    have hj := (Finsupp.ext_iff.mp hfull) j.succ
    simpa [positiveMultiplicityIndex, multiplicityIndex, fullMultiIndex] using hj

lemma product_affineVariables_eq_monomial {n : Nat} (f : Fin (n + 1) → Fin (n + 1)) :
    (∏ i : Fin (n + 1), affineVariable (R := R) (f i)) =
      MvPolynomial.monomial (positiveMultiplicityIndex f) 1 := by
  classical
  calc
    (∏ i : Fin (n + 1), affineVariable (R := R) (f i)) =
        ∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => f i = j),
          affineVariable (R := R) j := by
            symm
            exact Finset.prod_fiberwise' Finset.univ f (affineVariable (R := R))
    _ = ∏ j : Fin (n + 1), (affineVariable (R := R) j) ^ fiberCount f j := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [fiberCount, Finset.prod_const]
    _ = ∏ j ∈ Finset.univ, (MvPolynomial.X j : APoly (R := R) n) ^ fiberCount f j.succ := by
          rw [Fin.prod_univ_succ]
          simp [affineVariable]
    _ = MvPolynomial.monomial (positiveMultiplicityIndex f) 1 := by
          rw [MvPolynomial.prod_X_pow]
          rfl

lemma coeff_selected_affine_product {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (f : Fin (n + 1) → Fin (n + 1)) :
    MvPolynomial.coeff (fullMultiIndex n)
        (∏ i : Fin (n + 1), MvPolynomial.C (A i (f i)) * affineVariable (f i) : APoly (R := R) n) =
      if Function.Bijective f then ∏ i : Fin (n + 1), A i (f i) else 0 := by
  classical
  have hprod :
      (∏ i : Fin (n + 1), MvPolynomial.C (A i (f i)) * affineVariable (f i) : APoly (R := R) n) =
        MvPolynomial.C (∏ i : Fin (n + 1), A i (f i)) *
          MvPolynomial.monomial (positiveMultiplicityIndex f) 1 := by
    rw [Finset.prod_mul_distrib, ← map_prod, product_affineVariables_eq_monomial]
  rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  change (∏ i : Fin (n + 1), A i (f i)) *
      (if positiveMultiplicityIndex f = fullMultiIndex n then 1 else 0) =
    if Function.Bijective f then ∏ i : Fin (n + 1), A i (f i) else 0
  have hiff := positiveMultiplicityIndex_eq_full_iff_bijective f
  by_cases hidx : positiveMultiplicityIndex f = fullMultiIndex n
  · have hbij := hiff.mp hidx
    rw [if_pos hidx, if_pos hbij, mul_one]
  · have hnot : ¬ Function.Bijective f := fun hf => hidx (hiff.mpr hf)
    rw [if_neg hidx, if_neg hnot, mul_zero]

theorem coeff_affineProduct_eq_permanent {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    MvPolynomial.coeff (fullMultiIndex n) (affineProduct A) = A.permanent := by
  classical
  unfold affineProduct
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  calc
    (∑ f : Fin (n + 1) → Fin (n + 1),
      MvPolynomial.coeff (fullMultiIndex n)
        (∏ i : Fin (n + 1), MvPolynomial.C (A i (f i)) * affineVariable (f i))) =
      ∑ f : Fin (n + 1) → Fin (n + 1),
        if Function.Bijective f then ∏ i : Fin (n + 1), A i (f i) else 0 := by
          apply Finset.sum_congr rfl
          intro f hf
          exact coeff_selected_affine_product A f
    _ = ∑ f : {f : Fin (n + 1) → Fin (n + 1) // Function.Bijective f},
        ∏ i : Fin (n + 1), A i (f.1 i) := by
          calc
            _ = ∑ f ∈ Finset.univ with Function.Bijective f,
                ∏ i : Fin (n + 1), A i (f i) := by rw [← Finset.sum_filter]
            _ = ∑ f : {f : Fin (n + 1) → Fin (n + 1) // Function.Bijective f},
                ∏ i : Fin (n + 1), A i (f.1 i) := by
                  rw [← Finset.subtype_univ]
                  symm
                  exact Finset.sum_subtype_eq_sum_filter
                    (s := Finset.univ)
                    (f := fun f : Fin (n + 1) → Fin (n + 1) => ∏ i : Fin (n + 1), A i (f i))
    _ = A.permanent := by
          unfold Matrix.permanent
          exact Fintype.sum_equiv bijectiveFunctionsEquivPerm
            (fun f : {f : Fin (n + 1) → Fin (n + 1) // Function.Bijective f} =>
              ∏ i : Fin (n + 1), A i (f.1 i))
            (fun σ : Equiv.Perm (Fin (n + 1)) => ∏ i : Fin (n + 1), A (σ i) i)
            (by
              intro f
              let σ := bijectiveFunctionsEquivPerm f
              have hs : σ.symm = f.1 := by
                ext i
                rfl
              simpa [σ, hs] using
                (Equiv.prod_comp σ (fun i : Fin (n + 1) => A i (σ.symm i))).symm)

theorem coeff_affineProduct_eq_det_charTwo {n : Nat}
    (hchar : ∀ a : R, a + a = 0)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    MvPolynomial.coeff (fullMultiIndex n) (affineProduct A) = A.det := by
  rw [coeff_affineProduct_eq_permanent]
  unfold Matrix.permanent
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  symm
  exact perm_sign_smul_eq hchar σ _

lemma binaryField_add_self {E : Type} [Field E] [Algebra (ZMod 2) E] :
    ∀ a : E, a + a = 0 := by
  have htwo : (2 : E) = 0 := by
    calc
      (2 : E) = (algebraMap (ZMod 2) E) (2 : ZMod 2) := by
        exact (map_natCast (algebraMap (ZMod 2) E) 2).symm
      _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  intro a
  calc
    a + a = 2 * a := by ring
    _ = 0 := by rw [htwo]; simp

/-- For any binary finite-field basis, the affine product of all Frobenius
conjugate rows has a nonzero full-squarefree coefficient. -/
theorem binaryNorm_fullSquarefreeCoefficient_ne_zero
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (fullMultiIndex n)
      (affineProduct
        (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) ≠ 0 := by
  have hdim : Module.finrank (ZMod 2) E = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  have hφ : Function.Injective
      (fun i : Fin (n + 1) => FiniteField.frobeniusAlgHom (ZMod 2) E ^ i.val) := by
    intro i j h
    apply Fin.ext
    let ii : Fin (Module.finrank (ZMod 2) E) :=
      ⟨i.val, by simpa [hdim] using i.isLt⟩
    let jj : Fin (Module.finrank (ZMod 2) E) :=
      ⟨j.val, by simpa [hdim] using j.isLt⟩
    have heq : FiniteField.frobeniusAlgHom (ZMod 2) E ^ ii.val =
        FiniteField.frobeniusAlgHom (ZMod 2) E ^ jj.val := h
    have hij := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod 2) E).1 heq
    have hv := congrArg (fun z : Fin (Module.finrank (ZMod 2) E) => z.val) hij
    exact hv
  have hdet :
      (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)).det ≠ 0 := by
    have h := P06MooreBasis.algHomBasisMatrix_det_ne_zero b _ hφ
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card] using h
  rw [coeff_affineProduct_eq_det_charTwo (binaryField_add_self (E := E))]
  exact hdet

/-- The affine binary norm has coefficient exactly one on the product of all
nonconstant basis-coordinate variables. -/
theorem binaryNorm_fullSquarefreeCoefficient_eq_one
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (fullMultiIndex n)
      (affineProduct
        (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 := by
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
    Matrix.of fun i j => (b j) ^ (2 ^ i.val)
  have hdim : Module.finrank (ZMod 2) E = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  have horder : orderOf F = n + 1 := by
    simpa [F, hdim] using FiniteField.orderOf_frobeniusAlgHom (ZMod 2) E
  have hpow : F ^ (n + 1) = 1 := by
    simpa only [horder] using pow_orderOf_eq_one F
  have hcycle (x : E) : x ^ (2 ^ (n + 1)) = x := by
    have h := DFunLike.congr_fun hpow x
    simpa only [F, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card, AlgHom.one_apply] using h
  have happly (x : E) : F x = x ^ 2 := by
    simp only [F, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hstep (x : E) (k : Nat) : (x ^ (2 ^ k)) ^ 2 = x ^ (2 ^ (k + 1)) := by
    rw [pow_succ (2 : Nat) k, pow_mul]
  have hmap : F.toRingHom.mapMatrix A = A.submatrix (finRotate (n + 1)) id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, A, Matrix.of_apply]
    change F ((b j) ^ (2 ^ i.val)) =
      (b j) ^ (2 ^ ((finRotate (n + 1)) i).val)
    rw [happly]
    rcases i with ⟨i, hi⟩
    by_cases hl : i < n
    · have hr : finRotate (n + 1) ⟨i, hi⟩ = ⟨i + 1, by omega⟩ := by
        simpa using finRotate_of_lt hl
      rw [hr]
      exact hstep (b j) i
    · have heq : i = n := by omega
      subst i
      rw [finRotate_last']
      simpa only [Nat.pow_zero, pow_one] using (hstep (b j) n).trans (hcycle (b j))
  have hchar := binaryField_add_self (E := E)
  have hrotate : (A.submatrix (finRotate (n + 1)) id).det = A.det := by
    rw [Matrix.det_permute]
    simpa [Units.smul_def] using
      (perm_sign_smul_eq hchar (finRotate (n + 1)) A.det)
  have hfixed : A.det ^ 2 = A.det := by
    calc
      A.det ^ 2 = F.toRingHom A.det := (happly A.det).symm
      _ = (F.toRingHom.mapMatrix A).det := F.toRingHom.map_det A
      _ = (A.submatrix (finRotate (n + 1)) id).det := congrArg Matrix.det hmap
      _ = A.det := hrotate
  have hne : A.det ≠ 0 := by
    have h := binaryNorm_fullSquarefreeCoefficient_ne_zero b
    rw [coeff_affineProduct_eq_det_charTwo hchar] at h
    exact h
  have hdet : A.det = 1 := by
    apply mul_left_cancel₀ hne
    simpa [pow_two] using hfixed
  rw [coeff_affineProduct_eq_det_charTwo hchar]
  exact hdet

end P06AffineCoefficient


namespace P06AffineBoolean

open P06AffineCoefficient P06SquarefreeCoefficient

variable {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E]

def boolScalar {n : Nat} (a : Fin n → Bool) (j : Fin (n + 1)) : ZMod 2 :=
  Fin.cases 1 (fun k => if a k then 1 else 0) j

def affineValue {n : Nat} (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (a : Fin n → Bool) : E :=
  ∑ j : Fin (n + 1), (boolScalar a j) • b j

omit [Finite E] in
theorem affineValue_ne_zero {n : Nat} (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (a : Fin n → Bool) : affineValue b a ≠ 0 := by
  have hrepr : b.repr (affineValue b a) 0 = 1 := by
    simp [affineValue, map_sum, Module.Basis.repr_self, boolScalar]
    rw [Fin.sum_univ_succ]
    simp
  intro hz
  have h := congrArg (fun x : E => b.repr x 0) hz
  simp [hrepr] at h

omit [Finite E] in
theorem eval_affineVariable {n : Nat} (a : Fin n → Bool) (j : Fin (n + 1)) :
    MvPolynomial.eval (boolValue (E := E) a) (affineVariable (R := E) j) =
      algebraMap (ZMod 2) E (boolScalar a j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [affineVariable, boolScalar]
  · cases h : a k <;> simp [affineVariable, boolScalar, boolValue, h]

omit [Finite E] in
theorem eval_row_eq_frobenius {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) (a : Fin n → Bool)
    (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), (b j) ^ (2 ^ i.val) *
      algebraMap (ZMod 2) E (boolScalar a j)) = (affineValue b a) ^ (2 ^ i.val) := by
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E ^ i.val
  have hF (x : E) : F x = x ^ (2 ^ i.val) := by
    simp only [F, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  rw [← hF]
  unfold affineValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (b j) ^ (2 ^ i.val) * algebraMap (ZMod 2) E (boolScalar a j) =
    F.toLinearMap (boolScalar a j • b j)
  rw [F.toLinearMap.map_smul]
  change (b j) ^ (2 ^ i.val) * algebraMap (ZMod 2) E (boolScalar a j) =
    boolScalar a j • F (b j)
  rw [hF]
  simp [Algebra.smul_def, mul_comm]

theorem affineNorm_boolean_eval_eq_one {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) (a : Fin n → Bool) :
    MvPolynomial.eval (boolValue (E := E) a)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 := by
  have hdim : Module.finrank (ZMod 2) E = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  have hnormne : Algebra.norm (ZMod 2) (affineValue b a) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (affineValue_ne_zero b a)
  have hnormone : Algebra.norm (ZMod 2) (affineValue b a) = 1 := by
    have hsmall (z : ZMod 2) : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (hsmall _).resolve_left hnormne
  have hprod : (∏ i : Fin (n + 1), (affineValue b a) ^ (2 ^ i.val)) = 1 := by
    have h := FiniteField.algebraMap_norm_eq_prod_pow (ZMod 2) E (affineValue b a)
    rw [hdim, Finset.prod_range] at h
    simpa [hnormone, ZMod.card] using h.symm
  unfold affineProduct
  simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_C, Matrix.of_apply,
    eval_affineVariable, eval_row_eq_frobenius, hprod]

/-- The ordinary full-squarefree coefficient is one even though every
Boolean evaluation is the constant one. -/
theorem affineNorm_coefficient_and_boolean_constant {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (fullMultiIndex n)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 ∧
    ∀ a : Fin n → Bool, MvPolynomial.eval (boolValue (E := E) a)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 :=
  ⟨binaryNorm_fullSquarefreeCoefficient_eq_one b, affineNorm_boolean_eval_eq_one b⟩

/-- For a nonempty set of variables, ordinary coefficients need not be
preserved when a polynomial is restricted to Boolean inputs. -/
theorem affineNorm_boolean_equivalent_but_coefficient_differs {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (fullMultiIndex n)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 ∧
    (∀ a : Fin n → Bool, MvPolynomial.eval (boolValue (E := E) a)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) =
      MvPolynomial.eval (boolValue (E := E) a) (1 : APoly (R := E) n)) ∧
    MvPolynomial.coeff (fullMultiIndex n) (1 : APoly (R := E) n) = 0 := by
  have hindex : fullMultiIndex n ≠ 0 := by
    intro h
    have hz := congrArg (fun e : Fin n →₀ Nat => e ⟨0, hn⟩) h
    simpa [fullMultiIndex] using hz
  refine ⟨binaryNorm_fullSquarefreeCoefficient_eq_one b, ?_, ?_⟩
  · intro a
    simpa using affineNorm_boolean_eval_eq_one b a
  · rw [MvPolynomial.coeff_one]
    simp [Ne.symm hindex]

end P06AffineBoolean

theorem solution
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (P06AffineBoolean.normPolynomial b) = 1 ∧
    (∀ a : Fin n → Bool, MvPolynomial.eval (P06AffineBoolean.boolValue (E := E) a)
      (P06AffineBoolean.normPolynomial b) =
      MvPolynomial.eval (P06AffineBoolean.boolValue (E := E) a) (1 : MvPolynomial (Fin n) E)) ∧
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (1 : MvPolynomial (Fin n) E) = 0 := by
  simpa [P06AffineBoolean.normPolynomial] using
    P06AffineBoolean.affineNorm_boolean_equivalent_but_coefficient_differs hn b

#print axioms solution
