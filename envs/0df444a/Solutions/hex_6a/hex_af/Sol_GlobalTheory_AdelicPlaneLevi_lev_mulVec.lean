-- Prove2me | solution 1 for GlobalTheory.AdelicPlaneLevi.lev_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:26:34.793507+00:00
-- url     : https://prove2.me/submissions/b189e14d-4498-4e09-9021-2e6eeb7f72ec

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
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
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem solution (x y : Fin n → R) (t s : R) (u : Fin n → R) :
    lev c J x y t s *ᵥ u = u + ((t - 1) * fR c J u y) • x - ((s - 1) * fR c J u x) • y := by
  simp only [lev, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [fR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
  have hx1 : ∀ w : Fin n → R, ∑ k : Fin n, x i * w k * u k = (∑ k : Fin n, u k * w k) * x i := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  have hy1 : ∀ w : Fin n → R, ∑ k : Fin n, y i * w k * u k = (∑ k : Fin n, u k * w k) * y i := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  simp only [← Finset.mul_sum]
  rw [hx1, hy1]; ring
