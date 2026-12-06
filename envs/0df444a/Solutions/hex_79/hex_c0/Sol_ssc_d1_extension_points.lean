-- Prove2me | solution 1 for ssc_d1_extension_points
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.696386+00:00
-- url     : https://prove2.me/submissions/a72c2ee4-6a3d-48b5-8eb7-f39f4f971463

import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_b7.hex_4f.Thm_ssc_d1_extension_units
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
private theorem pointCoeff {R : Type} [CommRing R] {e : ℕ} (w : Fin e → Bool) (i : Fin e) :
    (Ssc.D1.binaryPoint (R:=R) w).coeff i.val = if w i then 1 else 0 := by
  classical
  unfold Ssc.D1.binaryPoint
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [Polynomial.coeff_monomial,if_neg (fun eq => ne (Fin.ext eq))]
  · simp

private theorem pointSmall {e : ℕ} (he : 0 < e) (w : Fin e → Bool) :
    (Ssc.D1.binaryPoint (R:=ZMod 2) w).natDegree < e := by
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=e-1) _) (by omega)
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (by have := i.isLt; omega)

private theorem reducePoint {e : ℕ} (p : ℕ) (w : Fin e → Bool) :
    (Ssc.D1.binaryPoint (R:=Ssc.D1.Scalars p) w).map (Ssc.D1.reduction p) = Ssc.D1.binaryPoint w := by
  classical
  unfold Ssc.D1.binaryPoint
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> simp

theorem solution {e : ℕ} (he : 0 < e) (p : ℕ) (f : Polynomial (Ssc.D1.Scalars p))
    (irr : Irreducible (f.map (Ssc.D1.reduction p))) (degree : (f.map (Ssc.D1.reduction p)).natDegree=e) :
    let point := fun word : Fin e → Bool => AdjoinRoot.mk f (Ssc.D1.binaryPoint word)
    ∀ x y : Fin e → Bool, x ≠ y → IsUnit (point x - point y) := by
  dsimp only
  intro x y diff
  rw [← map_sub]
  apply ssc_d1_extension_units
  rw [Polynomial.map_sub,reducePoint,reducePoint]
  apply (irr.coprime_iff_not_dvd.mpr ?_).symm
  intro divides
  let X := Ssc.D1.binaryPoint (R:=ZMod 2) x
  let Y := Ssc.D1.binaryPoint (R:=ZMod 2) y
  have nz : X-Y ≠ 0 := by
    intro zero
    have same := sub_eq_zero.mp zero
    apply diff
    funext i
    have h := congrArg (fun P : Polynomial (ZMod 2) => P.coeff i.val) same
    change (Ssc.D1.binaryPoint x).coeff i.val = (Ssc.D1.binaryPoint y).coeff i.val at h
    rw [pointCoeff,pointCoeff] at h
    cases ex : x i <;> cases ey : y i <;> simp [ex,ey] at *
  have small : (X-Y).natDegree < e :=
    (Polynomial.natDegree_sub_le X Y).trans_lt (max_lt (pointSmall he x) (pointSmall he y))
  exact (not_le_of_gt small) (degree ▸ Polynomial.natDegree_le_of_dvd divides nz)
