-- Prove2me | solution 1 for GlobalTheory.AdelicPlaneLevi.lev_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:26:39.637274+00:00
-- url     : https://prove2.me/submissions/a16c865f-daf2-4a94-816d-6e8336f21571

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {c J}
variable {x y : Fin n → R} (hxx : fR c J x x = 0) (hyy : fR c J y y = 0) (hxy : fR c J x y = 1)
  (hyx : fR c J y x = -1)
include hxx hyy hxy hyx

theorem solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j) (t s : R) (h1 : c t * s = 1) (h2 : t * c s = 1) :
    (lev c J x y t s)ᵀ * J * (lev c J x y t s).map c = J := by
  have hmv : ∀ u : Fin n → R,
      lev c J x y t s *ᵥ u = u + ((t - 1) * fR c J u y) • x - ((s - 1) * fR c J u x) • y := by
    intro u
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
  have hswap : ∀ a b : Fin n → R, c (fR c J a b) = -fR c J b a := by
    intro a b
    simp only [fR, dotProduct, Matrix.mulVec, map_sum, map_mul, hc, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hJ j i]; ring
  have hentry : ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      (Mᵀ * J * M.map c) i j = fR c J (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) := by
    intro M i j
    simp only [fR, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hfl : ∀ (a b d : Fin n → R) (p q : R) (w : Fin n → R),
      fR c J (a + p • b - q • d) w = fR c J a w + p * fR c J b w - q * fR c J d w := by
    intro a b d p q w
    simp only [fR, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfr : ∀ (w a b d : Fin n → R) (p q : R),
      fR c J w (a + p • b - q • d) = fR c J w a + c p * fR c J w b - c q * fR c J w d := by
    intro w a b d p q
    simp only [fR, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_sub, map_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsc : ∀ (r : R) (e : Fin n → R),
        ∑ k, w k * ∑ l, J k l * (r * e l) = r * ∑ k, w k * ∑ l, J k l * e l := by
      intro r e
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsc, hsc]
  ext i j
  rw [hentry]
  set u : Fin n → R := Pi.single i 1
  set v : Fin n → R := Pi.single j 1
  rw [hmv, hmv, hfl, hfr, hfr, hfr, hxx, hyy, hxy, hyx]
  have hvy : fR c J y v = -c (fR c J v y) := by rw [hswap, neg_neg]
  have hvx : fR c J x v = -c (fR c J v x) := by rw [hswap, neg_neg]
  have huv : fR c J u v = J i j := by
    simp [u, v, fR, dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite]
  rw [map_mul, map_mul, map_sub, map_sub, map_one, hvy, hvx, huv]
  linear_combination (fR c J u x * c (fR c J v y)) * h1 - (fR c J u y * c (fR c J v x)) * h2
