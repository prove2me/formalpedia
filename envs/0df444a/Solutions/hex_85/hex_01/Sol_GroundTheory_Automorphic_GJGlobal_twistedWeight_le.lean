-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.twistedWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:18.028596+00:00
-- url     : https://prove2.me/submissions/9bc33e4e-99dd-412f-aa69-ecb00adfcc59

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg
import Theorems.hex_e9.hex_11.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_mul_le
import Theorems.hex_bd.hex_56.Thm_GroundTheory_Automorphic_GJGlobal_finMat_apply
import Theorems.hex_34.hex_7f.Thm_GroundTheory_Automorphic_GJGlobal_finMat_mul
import Theorems.hex_d4.hex_b8.Thm_GroundTheory_Automorphic_GJGlobal_latticeWeight_nonneg
import Theorems.hex_86.hex_a5.Thm_GroundTheory_Automorphic_GJGlobal_ratMat_apply_snd
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7e.hex_fe.Thm_GroundTheory_Global_algebraMap_mem_idealFiniteAdeles_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K])}
    (hJ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ X : Matrix (Fin n) (Fin n) 𝔸ᶠ[K],
        (∀ i j, X i j ∈ idealFiniteAdeles I) → ∀ i j, (a * X * b) i j ∈ idealFiniteAdeles J)
    (M : ℕ) {x y : AdelicGLn.AdelicGL K n} (hx : finMat (x : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q)
    (hy : finMat ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q)
    (ξ : Matrix (Fin n) (Fin n) K) :
    twistedWeight I M x y ξ ≤ ((1 + infNorm (x : Matrix (Fin n) (Fin n) 𝔸[K])) *
      (1 + infNorm ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))) ^ M *
        latticeWeight J M ξ := by
  obtain ⟨W, hW⟩ : ∃ W, W = ((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
      ratMat ξ * (y : Matrix (Fin n) (Fin n) 𝔸[K]) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = infNorm (x : Matrix (Fin n) (Fin n) 𝔸[K]) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = infNorm ((y⁻¹ : AdelicGLn.AdelicGL K n) :
      Matrix (Fin n) (Fin n) 𝔸[K]) := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have ha0 : 0 ≤ a := ha ▸ infNorm_nonneg _
  have hb0 : 0 ≤ b := hb ▸ infNorm_nonneg _
  have hw0 : 0 ≤ infNorm W := infNorm_nonneg _
  rw [twistedWeight, ← hW]
  by_cases hbox : IsInBox I W
  · rw [if_pos hbox, mul_one]
    have hξ : ratMat ξ = (x : Matrix (Fin n) (Fin n) 𝔸[K]) * W *
        ((y⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) := by
      rw [hW, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc,
        Units.mul_inv, Matrix.one_mul]
    have hmemJ : ∀ i j, ξ i j ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := by
      intro i j
      have h1 := hJ _ hx _ hy (finMat W) (fun i j => hbox i j) i j
      rw [← finMat_mul, ← finMat_mul, ← hξ, finMat_apply, ratMat_apply_snd] at h1
      exact (algebraMap_mem_idealFiniteAdeles_iff J _).1 h1
    have hlw : latticeWeight J M ξ = ((1 + infNorm (ratMat ξ)) ^ M)⁻¹ := by
      unfold latticeWeight; rw [if_pos hmemJ]
    rw [hlw]
    have hR : infNorm (ratMat ξ) ≤ a * infNorm W * b := by
      rw [hξ, ha, hb]
      exact (infNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (infNorm_mul_le _ _)
        (infNorm_nonneg _))
    have hR0 : 0 ≤ infNorm (ratMat ξ) := infNorm_nonneg _
    have h1 : 1 + infNorm (ratMat ξ) ≤ (1 + a) * (1 + b) * (1 + infNorm W) := by
      nlinarith [mul_nonneg ha0 hb0, mul_nonneg (mul_nonneg ha0 hb0) hw0, mul_nonneg ha0 hw0,
        mul_nonneg hb0 hw0]
    have hpos : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
    have hRp : 0 < 1 + infNorm (ratMat ξ) := by linarith
    have hWp : 0 < 1 + infNorm W := by linarith
    calc ((1 + infNorm W) ^ M)⁻¹ = ((1 + a) * (1 + b)) ^ M *
          (((1 + a) * (1 + b) * (1 + infNorm W)) ^ M)⁻¹ := by
          rw [mul_pow ((1 + a) * (1 + b)), mul_inv, ← mul_assoc, mul_inv_cancel₀
            (pow_ne_zero _ hpos.ne'), one_mul]
      _ ≤ ((1 + a) * (1 + b)) ^ M * ((1 + infNorm (ratMat ξ)) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hRp M) (pow_le_pow_left₀ hRp.le
            h1 M)) (pow_nonneg hpos.le M)
  · rw [if_neg hbox, mul_zero]
    exact mul_nonneg (pow_nonneg (mul_nonneg (by linarith) (by linarith)) M)
      (latticeWeight_nonneg J M ξ)
end GroundTheory.Automorphic.GJGlobal
