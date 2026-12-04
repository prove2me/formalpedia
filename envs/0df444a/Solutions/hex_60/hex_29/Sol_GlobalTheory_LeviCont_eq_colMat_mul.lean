-- Prove2me | solution 1 for GlobalTheory.LeviCont.eq_colMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:38.435887+00:00
-- url     : https://prove2.me/submissions/37eb9139-7f12-48ce-b6a4-59e464eeee0c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
import Theorems.hex_c5.hex_20.Thm_GlobalTheory_LeviCont_mul_colMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviCont
namespace GlobalTheory.LeviCont
theorem _root_.solution {A : Type} [CommRing A] {n₁ : ℕ} (Q R : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) A) (hQR : Q * R = 1)
    (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A) (hQ : Q = colMat ι x y)
    (T : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) A) (Mh : Matrix (Fin n₁) (Fin n₁) A)
    (hx : T *ᵥ x = x) (hy : T *ᵥ y = y) (hι : T * ι = ι * Mh) : T = colMat (ι * Mh) x y * R := by
  calc T = T * (Q * R) := by rw [hQR, Matrix.mul_one]
    _ = (T * Q) * R := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_colMat, hx, hy, hι]
end GlobalTheory.LeviCont
