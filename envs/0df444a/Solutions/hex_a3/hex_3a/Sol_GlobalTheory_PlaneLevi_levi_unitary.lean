-- Prove2me | solution 1 for GlobalTheory.PlaneLevi.levi_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:09:15.272098+00:00
-- url     : https://prove2.me/submissions/5cb11731-cacf-4152-9f2f-337010de5ba7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable (x y : Fin n → E)
variable {x y}

theorem solution (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = J i j) (h : Hyp (σ := σ) (J := J) x y)
    {s : E} (hs : s ≠ 0) (hσs : σ s = s) : (levi σ J x y s)ᵀ * J * (levi σ J x y s).map σ = J := by
  have hswap : ∀ a b : Fin n → E, σ (form σ J a b) = form σ J b a := by
    intro a b
    simp only [form, dotProduct, Matrix.mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hJ j i]; ring
  have hentry : ∀ (M : Matrix (Fin n) (Fin n) E) (i j : Fin n),
      (Mᵀ * J * M.map σ) i j = form σ J (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) := by
    intro M i j
    simp only [form, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hlmv : ∀ v : Fin n → E,
      levi σ J x y s *ᵥ v = v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y := by
    intro v
    simp only [levi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
    have h1 : ∀ w : Fin n → E, ∑ k : Fin n, x i * w k * v k = (∑ k : Fin n, v k * w k) * x i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∀ w : Fin n → E, ∑ k : Fin n, y i * w k * v k = (∑ k : Fin n, v k * w k) * y i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [← Finset.mul_sum]
    rw [h1, h2]
    ring
  ext i j
  rw [hentry]
  set u : Fin n → E := Pi.single i 1
  set v : Fin n → E := Pi.single j 1
  rw [hlmv, hlmv]
  have hfl : ∀ a b c : Fin n → E, ∀ p q : E,
      form σ J (a + p • b + q • c) (v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y) =
      form σ J a (v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y) +
      p * form σ J b (v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y) +
      q * form σ J c (v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y) := by
    intro a b c p q
    simp only [form, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfr : ∀ w a b c : Fin n → E, ∀ p q : E,
      form σ J w (a + p • b + q • c) =
      form σ J w a + σ p * form σ J w b + σ q * form σ J w c := by
    intro w a b c p q
    simp only [form, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, mul_add, Finset.sum_add_distrib]
    have hsc : ∀ (c : E) (d : Fin n → E),
        ∑ k, w k * ∑ l, J k l * (c * d l) = c * ∑ k, w k * ∑ l, J k l * d l := by
      intro c d
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsc, hsc]
  rw [hfl, hfr, hfr, hfr, h.xx, h.yy, h.xy, h.yx]
  have hσinv : σ s⁻¹ = s⁻¹ := by rw [map_inv₀, hσs]
  have h1 : σ ((s - 1) * form σ J v y) = (s - 1) * form σ J y v := by
    rw [map_mul, map_sub, hσs, map_one, hswap]
  have h2 : σ ((s⁻¹ - 1) * form σ J v x) = (s⁻¹ - 1) * form σ J x v := by
    rw [map_mul, map_sub, hσinv, map_one, hswap]
  rw [h1, h2]
  have huv : form σ J u v = J i j := by
    simp [u, v, form, dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite]
  rw [huv]
  field_simp [hs]
  ring
