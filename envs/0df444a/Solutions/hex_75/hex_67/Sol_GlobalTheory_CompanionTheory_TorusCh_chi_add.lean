-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.chi_add
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:03:44.475752+00:00
-- url     : https://prove2.me/submissions/d94dffea-d6a0-40dd-95f6-7fd3f4a214d4

import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.CompanionTheory.TorusCh Matrix

theorem aux_comm {n : ℕ} {R : Type} [CommRing R] (X : Matrix (Fin n) (Fin n) R) (t : GL (Fin n) R) (h : t.val * X = X * t.val) :
    (t⁻¹ : GL (Fin n) R).val * X = X * (t⁻¹ : GL (Fin n) R).val := by
  have c : Commute (t.val) X := h
  exact (c.units_inv_left).eq

theorem aux_key {n : ℕ} {R : Type} [CommRing R] (e t t' : Matrix (Fin n) (Fin n) R) (he : e * e = e) (h : t * e = e * t) :
    (1 + e * (t - 1)) * (1 + e * (t' - 1)) = 1 + e * (t * t' - 1) := by
  have c : (t - 1) * e = e * (t - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, h]
  have q : e * (t - 1) * (e * (t' - 1)) = e * ((t - 1) * (t' - 1)) := by
    rw [mul_assoc, ← mul_assoc (t - 1), c, mul_assoc, ← mul_assoc e, he]
  have r : e * (t * t' - 1) = e * (t - 1) + e * (t' - 1) + e * ((t - 1) * (t' - 1)) := by
    rw [← mul_add, ← mul_add]
    congr 1
    noncomm_ring
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, q, r]
  abel
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution (a b : Matrix (Fin n) (Fin n) E) (hab : a * b = 0) (t : GA E n)
    (hb : t.val * rm b = rm b * t.val) : chi (a + b) t = chi a t * chi b t  := by
  unfold chi
  rw [← Matrix.det_mul]
  congr 1
  have ab : rm a * rm b = 0 := by
    unfold rm; rw [← Matrix.map_mul, hab, Matrix.map_zero _ (map_zero _)]
  have c : (t.val - 1) * rm b = rm b * (t.val - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, hb]
  have ra : rm (a + b) = rm a + rm b := by
    unfold rm; rw [Matrix.map_add _ (map_add _)]
  have z : rm a * (t.val - 1) * (rm b * (t.val - 1)) = 0 := by
    rw [mul_assoc, ← mul_assoc (t.val - 1), c, mul_assoc, ← mul_assoc (rm a), ab, zero_mul]
  rw [ra, add_mul (1 : Matrix (Fin n) (Fin n) (Ad E)), one_mul, mul_add, mul_one, z, add_zero, add_mul (rm a), add_assoc]
  exact congrArg (fun M => (1 : Matrix (Fin n) (Fin n) (Ad E)) + M) (add_comm _ _)

