-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.uw_inv_mulVec_eI
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:18:38.891082+00:00
-- url     : https://prove2.me/submissions/ae174e87-9ca4-4e5b-a04b-ff97d9510167

import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open scoped ComplexConjugate

namespace Aux
variable {k r : ℕ}
def sg (k r : ℕ) (i : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) :=
  if r ≤ i.val ∧ i.val ≤ r + k then i else ⟨2 * r + k - i.val, by omega⟩
def sn (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ := if i.val = r + k then -1 else 1

theorem hpk (i j : Fin (2 * r + k + 1)) : Hpk k r i j = if j = sg k r i then sn k r i else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold Hpk sg sn
  by_cases hm : r ≤ i.val ∧ i.val ≤ r + k
  · rw [if_pos hm, if_neg (by omega), if_neg (by omega)]
    by_cases e : j = i
    · subst e; rw [if_pos ⟨hm.1, hm.2, rfl⟩, if_pos rfl]
    · rw [if_neg (fun h => e h.2.2.symm), if_neg e]
  · rw [if_neg hm]
    have hne : i.val ≠ r + k := by omega
    by_cases e : j = (⟨2 * r + k - i.val, by omega⟩ : Fin (2 * r + k + 1))
    · rw [if_pos e, if_neg hne]
      have ev : j.val = 2 * r + k - i.val := congrArg Fin.val e
      by_cases h1 : i.val < r
      · rw [if_pos ⟨h1, by omega⟩]
      · rw [if_neg (fun h => h1 h.1), if_pos ⟨by omega, by omega⟩]
    · rw [if_neg e]
      have ev : j.val ≠ 2 * r + k - i.val := fun h => e (Fin.ext h)
      rw [if_neg (fun h => ev (by omega)), if_neg (fun h => ev (by omega)), if_neg (fun h => hm ⟨h.1, h.2.1⟩)]

theorem sgsg (i : Fin (2 * r + k + 1)) : sg k r (sg k r i) = i := by
  have hi := i.isLt
  unfold sg
  by_cases hm : r ≤ i.val ∧ i.val ≤ r + k
  · rw [if_pos hm, if_pos hm]
  · rw [if_neg hm, if_neg (by simp only; omega)]
    apply Fin.ext
    show 2 * r + k - (2 * r + k - i.val) = i.val
    omega

theorem snsg (i : Fin (2 * r + k + 1)) : sn k r (sg k r i) * sn k r i = 1 := by
  have hi := i.isLt
  unfold sg
  by_cases hm : r ≤ i.val ∧ i.val ≤ r + k
  · rw [if_pos hm]; unfold sn; split_ifs <;> norm_num
  · rw [if_neg hm]
    unfold sn
    rw [if_neg (by simp only; omega), if_neg (by omega), one_mul]

theorem hh : (Hpk k r : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (sg k r i)]
  · rw [hpk, hpk, if_pos rfl, sgsg, Matrix.one_apply]
    by_cases e : j = i
    · rw [if_pos e, if_pos e.symm, mul_comm, snsg]
    · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
  · intro b _ hb
    rw [hpk i, if_neg hb, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem detH : (Hpk k r : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (hh (k := k) (r := r))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem unit_det {y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hy : y ∈ UH (Hpk k r)) :
    IsUnit y.det := by
  refine isUnit_iff_ne_zero.2 (fun h => ?_)
  have := congrArg Matrix.det (show yᴴ * Hpk k r * y = Hpk k r from hy)
  rw [Matrix.det_mul, h, mul_zero] at this
  exact detH this.symm

theorem inv_mem {y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hy : y ∈ UH (Hpk k r)) :
    y⁻¹ ∈ UH (Hpk k r) := by
  have hu := unit_det hy
  have h : yᴴ * Hpk k r * y = Hpk k r := hy
  show (y⁻¹)ᴴ * Hpk k r * y⁻¹ = Hpk k r
  have e1 : (y⁻¹)ᴴ * yᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one]
  calc (y⁻¹)ᴴ * Hpk k r * y⁻¹ = (y⁻¹)ᴴ * (yᴴ * Hpk k r * y) * y⁻¹ := by rw [h]
    _ = ((y⁻¹)ᴴ * yᴴ) * Hpk k r * (y * y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Hpk k r := by rw [e1, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]

theorem sg_eI (a : Fin r) : sg k r (eI k r a) = esI k r a := by
  unfold sg
  rw [if_neg (by show ¬ (r ≤ a.val ∧ a.val ≤ r + k); omega)]
  rfl

theorem sg_esI (a : Fin r) : sg k r (esI k r a) = eI k r a := by
  rw [← sg_eI, sgsg]

theorem row_eI (b : Fin r) (x : Fin (2 * r + k + 1)) : Hpk k r (eI k r b) x = if x = esI k r b then 1 else 0 := by
  rw [hpk, sg_eI]
  unfold sn
  rw [if_neg (show (eI k r b).val ≠ r + k by show b.val ≠ r + k; omega)]

theorem row_esI (b : Fin r) (x : Fin (2 * r + k + 1)) : Hpk k r (esI k r b) x = if x = eI k r b then 1 else 0 := by
  rw [hpk, sg_esI]
  unfold sn
  rw [if_neg (show (esI k r b).val ≠ r + k by show 2 * r + k - b.val ≠ r + k; omega)]

theorem coord (w : Fin (2 * r + k + 1) → ℂ) (a : Fin r) : (Hpk k r *ᵥ w) (esI k r a) = w (eI k r a) := by
  show ∑ x, Hpk k r (esI k r a) x * w x = _
  simp only [row_esI, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem inv_eI {E : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hu : E ∈ UH (Hpk k r))
    (hfix : ∀ a : Fin r, E *ᵥ bvec (esI k r a) = bvec (esI k r a)) (w : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    (E⁻¹ *ᵥ w) (eI k r a) = w (eI k r a) := by
  have h : Eᴴ * Hpk k r * E = Hpk k r := hu
  have e1 : Hpk k r *ᵥ (E⁻¹ *ᵥ w) = Eᴴ *ᵥ (Hpk k r *ᵥ w) := by
    conv_lhs => rw [← h]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Eᴴ * Hpk k r),
      Matrix.mul_nonsing_inv _ (unit_det hu), Matrix.mul_one]
  rw [← coord (E⁻¹ *ᵥ w) a, e1, ← coord w a]
  have col : ∀ x, E x (esI k r a) = if x = esI k r a then 1 else 0 := by
    intro x
    have := congrFun (hfix a) x
    unfold bvec at this
    rw [Matrix.mulVec_single_one] at this
    rw [show E x (esI k r a) = E.col (esI k r a) x from rfl, this, Pi.single_apply]
  show ∑ x, (Eᴴ) (esI k r a) x * (Hpk k r *ᵥ w) x = _
  simp only [Matrix.conjTranspose_apply, col, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ellc (Z : Fin (2 * r + k + 1) → ℂ) (E : B.Mat k r) (hE : E ∈ UWset k r Z) (g : B.Mat k r) :
    ell k r Z (E⁻¹ * g * E) = ell k r Z g := by
  have hfix : ∀ a : Fin r, E *ᵥ bvec (esI k r a) = bvec (esI k r a) := fun a => (hE.2.1 a).2
  have ent : ∀ i j : Fin r, (E⁻¹ * g * E) (eI k r i) (eI k r j) = g (eI k r i) (eI k r j) := by
    intro i j
    have e : (fun x => (E⁻¹ * g * E) x (eI k r j)) = E⁻¹ *ᵥ (g *ᵥ (E *ᵥ bvec (eI k r j))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      unfold bvec
      rw [Matrix.mulVec_single_one]
      rfl
    have := congrFun e (eI k r i)
    rw [this, inv_eI hE.1 hfix, (hE.2.1 j).1]
    unfold bvec
    rw [Matrix.mulVec_single_one]
    rfl
  have zz : ∀ i : Fin r, ((E⁻¹ * g * E) *ᵥ Z) (eI k r i) = (g *ᵥ Z) (eI k r i) := by
    intro i
    rw [← Matrix.mulVec_mulVec, hE.2.2, ← Matrix.mulVec_mulVec, inv_eI hE.1 hfix]
  unfold ell
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs
  · exact ent _ _
  · exact zz _
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
theorem _root_.solution {r : ℕ} (Z : Fin (2 * r + k + 1) → ℂ) (E : B.Mat k r) (hE : E ∈ UWset k r Z)
    (w : Fin (2 * r + k + 1) → ℂ) (a : Fin r) : (E⁻¹ *ᵥ w) (eI k r a) = w (eI k r a)  := by
  exact Aux.inv_eI hE.1 (fun a => (hE.2.1 a).2) w a

