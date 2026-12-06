-- Prove2me | solution 1 for GlobalTheory.PlaneLevi.levi_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:09:14.452922+00:00
-- url     : https://prove2.me/submissions/04ebd10b-d7a7-46c2-995e-dbff08a5ad0f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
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

theorem solution (h : Hyp (σ := σ) (J := J) x y) {s : E} (hs : s ≠ 0) :
    levi σ J x y s * levi σ J x y s⁻¹ = 1 := by
  have hlmv : ∀ (t : E) (v : Fin n → E),
      levi σ J x y t *ᵥ v = v + ((t - 1) * form σ J v y) • x + ((t⁻¹ - 1) * form σ J v x) • y := by
    intro t v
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
  have hmul : ∀ v : Fin n → E, (levi σ J x y s * levi σ J x y s⁻¹) *ᵥ v = v := by
    intro v
    rw [← Matrix.mulVec_mulVec, hlmv, hlmv]
    have hflin : ∀ a b : Fin n → E, ∀ c d : E, ∀ u : Fin n → E,
        form σ J (v + c • a + d • b) u = form σ J v u + c * form σ J a u + d * form σ J b u := by
      intro a b c d u
      simp only [form, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hflin, hflin, h.xx, h.yy, h.xy, h.yx, inv_inv]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hs]
    ring
  ext i j
  have h1 := congr_fun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1
