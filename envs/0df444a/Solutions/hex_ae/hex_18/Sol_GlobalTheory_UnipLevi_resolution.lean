-- Prove2me | solution 1 for GlobalTheory.UnipLevi.resolution
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:22.237994+00:00
-- url     : https://prove2.me/submissions/e919273e-52bb-490f-8807-294f06b08561

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_a7.hex_f7.Thm_GlobalTheory_UnipLevi_ct_ct
import Theorems.hex_ad.hex_1e.Thm_GlobalTheory_UnipLevi_ct_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
theorem solution {E : Type} [Field E] {n r k : ℕ} (s : E →+* E) (hs : ∀ x, s (s x) = x)
    (G : Matrix (Fin n) (Fin n) E) (hGh : cT s G = G) (C C' : Matrix (Fin n) (Fin r) E) (B : Matrix (Fin n) (Fin k) E)
    (Gp Gpi : Matrix (Fin k) (Fin k) E) (hGp : Gpi * Gp = 1) (hn : n = k + 2 * r)
    (hcc : cT s C * G * C = 0) (hcc' : cT s C * G * C' = 1) (hc'c' : cT s C' * G * C' = 0)
    (hc'b : cT s C' * G * B = 0) (hcb : cT s C * G * B = 0) (hbb : cT s B * G * B = Gp) :
    1 - C * (cT s C' * G) - C' * (cT s C * G) = B * (Gpi * cT s B * G) := by
  classical
  have swap : ∀ {a b : ℕ} (P : Matrix (Fin n) (Fin a) E) (Q : Matrix (Fin n) (Fin b) E),
      cT s (cT s P * G * Q) = cT s Q * G * P := by
    intro a b P Q
    rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs, Matrix.mul_assoc]
  have hc'c : cT s C' * G * C = 1 := by rw [← swap, hcc', _root_.Formalism.UG.cT_one]
  have hbc : cT s B * G * C = 0 := by rw [← swap, hcb, ct_zero]
  have hbc' : cT s B * G * C' = 0 := by rw [← swap, hc'b, ct_zero]
  have e : (Fin r ⊕ (Fin k ⊕ Fin r)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have l1 : Gpi * cT s B * G * C = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s B), hbc, Matrix.mul_zero]
  have l2 : Gpi * cT s B * G * B = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s B), hbb, hGp]
  have l3 : Gpi * cT s B * G * C' = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s B), hbc', Matrix.mul_zero]
  have hLP : Matrix.fromRows (cT s C' * G) (Matrix.fromRows (Gpi * cT s B * G) (cT s C * G)) *
      Matrix.fromCols C (Matrix.fromCols B C') = 1 := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
      hc'c, hc'b, hc'c', hcc, hcc', l1, l2, l3, hcb, Matrix.fromCols_zero, Matrix.fromRows_zero, Matrix.fromBlocks_one,
      Matrix.fromBlocks_one]
  have hPL := (Matrix.mul_eq_one_comm_of_equiv e).mp hLP
  rw [Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows] at hPL
  rw [← hPL]
  abel
