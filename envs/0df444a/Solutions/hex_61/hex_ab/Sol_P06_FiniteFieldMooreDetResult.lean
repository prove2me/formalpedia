-- Prove2me | solution 1 for P06_FiniteFieldMooreDetResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:05:01.633484+00:00
-- url     : https://prove2.me/submissions/493f37d8-41b4-4e55-a15c-be3c06a7377a

import Definitions.hex_38.hex_07.Def_P06_FiniteFieldMooreMatrix
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

noncomputable section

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

/-- For a finite field extension, the powers of Frobenius evaluated on any
base-field basis have nonzero determinant. -/
theorem frobeniusBasisMatrix_det_ne_zero [Fintype K] [Finite E]
    (b : Module.Basis (Fin (Module.finrank K E)) K E) :
    (Matrix.of fun i j : Fin (Module.finrank K E) =>
      (FiniteField.frobeniusAlgHom K E ^ i.val) (b j)).det ≠ 0 := by
  apply algHomBasisMatrix_det_ne_zero b
  exact (FiniteField.bijective_frobeniusAlgHom_pow K E).1

/-- The same matrix, with Frobenius powers written as ordinary field powers. -/
theorem frobeniusBasisMatrix_explicit_det_ne_zero [Fintype K] [Finite E]
    (b : Module.Basis (Fin (Module.finrank K E)) K E) :
    (Matrix.of fun i j : Fin (Module.finrank K E) =>
      (b j) ^ (Fintype.card K ^ i.val)).det ≠ 0 := by
  have h := frobeniusBasisMatrix_det_ne_zero b
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

/-- In characteristic two the matrix entries are exactly the powers used by
the Frobenius conjugates of an affine norm. -/
theorem binaryFrobeniusBasisMatrix_det_ne_zero [Finite E]
    [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) E)) (ZMod 2) E) :
    (Matrix.of fun i j : Fin (Module.finrank (ZMod 2) E) =>
      (b j) ^ (2 ^ i.val)).det ≠ 0 := by
  simpa only [ZMod.card] using frobeniusBasisMatrix_explicit_det_ne_zero b

example :
    (Matrix.of fun _i j : Fin 1 =>
      (1 : (ZMod 2) →ₐ[ZMod 2] ZMod 2) ((Module.Basis.singleton (Fin 1) (ZMod 2)) j)).det ≠ 0 := by
  apply algHomBasisMatrix_det_ne_zero (Module.Basis.singleton (Fin 1) (ZMod 2))
  intro i j _
  exact Subsingleton.elim _ _

#print axioms algHomBasisMatrix_det_ne_zero
#print axioms frobeniusBasisMatrix_det_ne_zero
#print axioms frobeniusBasisMatrix_explicit_det_ne_zero
#print axioms binaryFrobeniusBasisMatrix_det_ne_zero

end P06MooreBasis


/-- The concrete Moore matrix of any basis of a finite field extension is nonsingular. -/
theorem solution {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
    [Algebra K E] (b : Module.Basis (Fin (Module.finrank K E)) K E) :
    (P06_FiniteFieldMooreMatrix K E b).det ≠ 0 := by
  exact P06MooreBasis.frobeniusBasisMatrix_explicit_det_ne_zero b

noncomputable def singletonBinaryBasis :
    Module.Basis (Fin (Module.finrank (ZMod 2) (ZMod 2))) (ZMod 2) (ZMod 2) :=
  (Module.Basis.singleton (Fin 1) (ZMod 2)).reindex
    (finCongr (Module.finrank_self (ZMod 2)).symm)

example : (P06_FiniteFieldMooreMatrix (ZMod 2) (ZMod 2) singletonBinaryBasis).det ≠ 0 :=
  solution singletonBinaryBasis

example (b : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 2)))
    (ZMod 2) (GaloisField 2 2)) :
    (P06_FiniteFieldMooreMatrix (ZMod 2) (GaloisField 2 2) b).det ≠ 0 :=
  solution b

#print axioms solution
