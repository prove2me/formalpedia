-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.orthogonalizeKraus
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:43:42.931809+00:00
-- url     : https://prove2.me/submissions/0f6a1a0e-0ef4-46e0-8203-a11b8924474e

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

namespace KrausBasis
open Matrix
def vec (A : L → Matrix J I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun p l => A l p.2 p.1

lemma equalMap (A B : L → Matrix J I ℂ)
    (h : vec A * (vec A)ᴴ = vec B * (vec B)ᴴ) (X : Matrix I I ℂ) :
    krausApply A X = krausApply B X := by
  have he (F : L → Matrix J I ℂ) (i j : J) : krausApply F X i j =
      ∑ y, ∑ x, (vec F * (vec F)ᴴ) (x,i) (y,j) * X x y := by
    simp only [krausApply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      vec,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  rw [he,he,h]

lemma pair (A : L → Matrix J I ℂ) (i j : L) :
    ((A i)ᴴ * A j).trace = ((vec A)ᴴ * vec A) i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    vec,Matrix.of_apply,Fintype.sum_prod_type]
end KrausBasis

theorem solution [Nonempty I] [Nonempty J]
    (B : L → Matrix J I ℂ) (hB : IsKrausFamily B) (hm : MinimalKraus B) :
    ∃ U : Matrix.unitaryGroup L ℂ,
      let A : L → Matrix J I ℂ := fun m => ∑ j, ((U : Matrix L L ℂ)ᴴ j m) • B j
      (∀ X, krausApply A X = krausApply B X) ∧ MinimalKraus A ∧
        ∀ l m, l ≠ m → ((A l)ᴴ * A m).trace = 0 := by
  let M := KrausBasis.vec B
  let h := Matrix.isHermitian_conjTranspose_mul_self M
  let V := h.eigenvectorUnitary
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have hv' : V.val * V.valᴴ = 1 := V.property.2
  refine ⟨V⁻¹,?_⟩
  let A := fun m => ∑ j, (V.val j m) • B j
  have ha : KrausBasis.vec A = M * V.val := by
    ext ⟨i,j⟩ l
    simp [M,KrausBasis.vec,A,Matrix.mul_apply,Matrix.sum_apply,mul_comm]
  have e : ∀ X, krausApply A X = krausApply B X := by
    apply KrausBasis.equalMap
    rw [ha,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M,hv',Matrix.mul_one]
  rw [show (V⁻¹ : Matrix.unitaryGroup L ℂ).valᴴ = V.val from Matrix.conjTranspose_conjTranspose _]
  refine ⟨e,fun r C hc => hm r C (fun X => (e X).symm.trans (hc X)),?_⟩
  intro l m hlm
  change ((A l)ᴴ * A m).trace = 0
  rw [KrausBasis.pair,ha,Matrix.conjTranspose_mul,Matrix.mul_assoc V.valᴴ,
    ← Matrix.mul_assoc Mᴴ]
  have hd : Mᴴ * M = V.val * Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) * V.valᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [hd,Matrix.mul_assoc _ V.valᴴ,hv,Matrix.mul_one,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.diagonal_apply_ne _ hlm]

end
