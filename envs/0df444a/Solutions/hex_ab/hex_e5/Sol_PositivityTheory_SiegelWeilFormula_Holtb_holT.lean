-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Holtb.holT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:46.300339+00:00
-- url     : https://prove2.me/submissions/77768a34-fa5f-4a97-8bb0-f8e6c8f01b2d

import Mathlib
import Definitions.hex_2c.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicTranslationLevi
import Definitions.hex_22.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_IntHol
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
import Definitions.hex_e7.hex_f7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_HolomorphicAverageUniform
import Theorems.hex_47.hex_07.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_convex_dom__34dc95fbb851
import Theorems.hex_43.hex_36.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_isOpen_dom__57a58aee5343
import Theorems.hex_eb.hex_2c.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
import Theorems.hex_5f.hex_11.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409
import Theorems.hex_f0.hex_f1.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_levi__7b86a1e65a9d
import Theorems.hex_7f.hex_4f.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nU__9bdb97fe853e
import Theorems.hex_b9.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj__bfbe0cabf23a
import Theorems.hex_8b.hex_15.Thm_P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578
import Theorems.hex_1b.hex_c3.Thm_P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___4e7ef46e83d1
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ImM_add
import Theorems.hex_e4.hex_99.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_ImM
import Theorems.hex_49.hex_a2.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_herm
import Theorems.hex_e3.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_dom_iff
import Theorems.hex_46.hex_b5.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_eig_bounds
import Theorems.hex_03.hex_71.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_herm_im
import Theorems.hex_02.hex_12.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_herm_re
import Theorems.hex_e0.hex_e7.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_mem_dom_iff
import Theorems.hex_6d.hex_f4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_mem_dom_of
import Theorems.hex_a3.hex_7d.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ImM_le
import Theorems.hex_a1.hex_e4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ReM_le
import Theorems.hex_4b.hex_9a.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_form_le
import Theorems.hex_67.hex_5c.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_posdef_factor
import Theorems.hex_51.hex_eb.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_re_form_smul
import Theorems.hex_7b.hex_5f.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_spherical_section_levi_mul
import Theorems.hex_bf.hex_d1.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_spherical_section_ne_zero_group
import Theorems.hex_03.hex_83.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_spherical_section_unipotent_invariant
import Theorems.hex_fe.hex_f3.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_split_re_im
import Theorems.hex_76.hex_46.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nm
import Theorems.hex_c3.hex_d4.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_mul
import Theorems.hex_9b.hex_e2.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_upper
import Theorems.hex_0a.hex_1e.Thm_PositivityTheory_SiegelWeilFormula_Holtb_bmap_surj
import Theorems.hex_24.hex_d0.Thm_PositivityTheory_SiegelWeilFormula_Holtb_continuous_mR
import Theorems.hex_ef.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_Holtb_differentiableOn_integral_of_bdd
import Theorems.hex_91.hex_59.Thm_PositivityTheory_SiegelWeilFormula_Holtb_negConj_mem
import Theorems.hex_18.hex_79.Thm_PositivityTheory_SiegelWeilFormula_Holtb_negConj_negConj
import Theorems.hex_92.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_Holtb_norm_negConj_sub
import Theorems.hex_1e.hex_f8.Thm_PositivityTheory_SiegelWeilFormula_Holtb_zpow_cond
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
private theorem conjTranspose_I_smul_add_sub_eq_neg_two_I (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (h1 : -(Cᴴ * A) + Aᴴ * C = 0) (h2 : -(Cᴴ * B) + Aᴴ * D = 1)
    (h3 : -(Dᴴ * A) + Bᴴ * C = -1) (h4 : -(Dᴴ * B) + Bᴴ * D = 0) :
    (Complex.I • A + B)ᴴ * (Complex.I • C + D) - (Complex.I • C + D)ᴴ * (Complex.I • A + B)
      = (-(2 * Complex.I)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  linear_combination (norm := skip) h1 + h4 + (-Complex.I) • h2 + Complex.I • h3
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
private theorem posDef_imM_mul_inv_of_skew_relation (X U : Matrix (Fin n) (Fin n) ℂ)
    (hk : Xᴴ * U - Uᴴ * X = (-(2 * Complex.I)) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (imM (X * U⁻¹)).PosDef := by
  have hker : ∀ v, U *ᵥ v = 0 → v = 0 := by
    intro v hv
    have e : star v ⬝ᵥ ((Xᴴ * U - Uᴴ * X) *ᵥ v)
        = star v ⬝ᵥ (((-(2 * Complex.I)) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v) := by
      rw [hk]
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      zero_sub, dotProduct_neg, dotProduct_mulVec, ← star_mulVec, hv, star_zero, zero_dotProduct,
      neg_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at e
    have h2I : -(2 * Complex.I) ≠ 0 := by simp
    have hvv : star v ⬝ᵥ v = 0 := (mul_eq_zero.1 e.symm).resolve_left h2I
    exact dotProduct_star_self_eq_zero.1 hvv
  have hinj : Function.Injective U.mulVec := by
    intro v w hvw
    have h0 : U *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact hvw
    exact sub_eq_zero.1 (hker _ h0)
  have hU : IsUnit U := mulVec_injective_iff_isUnit.1 hinj
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).1 hU)
  have hc : (U⁻¹)ᴴ * Uᴴ = 1 := by
    rw [← conjTranspose_mul, hUU, conjTranspose_one]
  have e1 : X * U⁻¹ - (X * U⁻¹)ᴴ = (U⁻¹)ᴴ * (Uᴴ * X - Xᴴ * U) * U⁻¹ := by
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (U⁻¹)ᴴ Uᴴ X, hc,
      Matrix.one_mul, ← Matrix.mul_assoc (U⁻¹)ᴴ Xᴴ U, Matrix.mul_assoc _ U U⁻¹, hUU, Matrix.mul_one]
  have e2 : Uᴴ * X - Xᴴ * U = (2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← neg_sub, hk, neg_smul, neg_neg]
  have e3 : imM (X * U⁻¹) = (U⁻¹)ᴴ * 1 * U⁻¹ := by
    unfold imM
    rw [e1, e2, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hs : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      ring_nf
      simp [Complex.I_sq]
    rw [hs, one_smul]
  have hinv : Function.Injective (U⁻¹).mulVec := by
    intro v w hvw
    have := congrArg (fun z => U *ᵥ z) hvw
    simpa [Matrix.mulVec_mulVec, hUU] using this
  rw [e3]
  exact Matrix.PosDef.one.conjTranspose_mul_mul_same hinv
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem zOf_mem' (y : GR n) : zOf y ∈ Dom n := by
  have hM : (mR y)ᴴ * JJ n * mR y = JJ n := y.2
  have hblk : mR y = fromBlocks (toBlocks₁₁ (mR y)) (toBlocks₁₂ (mR y)) (toBlocks₂₁ (mR y))
      (toBlocks₂₂ (mR y)) :=
    (fromBlocks_toBlocks _).symm
  rw [hblk, JJ, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hM
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add] at hM
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.fromBlocks_inj.1 hM
  have hk := conjTranspose_I_smul_add_sub_eq_neg_two_I _ _ _ _ h1 h2 h3 h4
  refine (mem_dom_iff (n := n) (zOf y)).2 ?_
  exact posDef_imM_mul_inv_of_skew_relation _ _ hk
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
private theorem herm_Hpk_smul_left (k : EE n) (hk : (Matrix.of k).IsHermitian) (t : ℝ) :
    (Matrix.of ((t : ℂ) • k)).IsHermitian := by
  ext i j
  have h2 := congrFun (congrFun hk i) j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at h2 ⊢
  simp [h2]
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem const_of_transl (G : EE n → ℂ) (hG : DifferentiableOn ℂ G (Dom n))
    (hT : ∀ W ∈ Dom n, ∀ k : EE n, (Matrix.of k).IsHermitian → G (W + k) = G W) :
    ∀ W ∈ Dom n, ∀ W' ∈ Dom n, G W = G W' := by
  have key : ∀ W ∈ Dom n, fderiv ℂ G W = 0 := by
    intro W hW
    have hGd : HasFDerivAt G (fderiv ℂ G W) W :=
      ((hG W hW).differentiableAt (isOpen_dom'.mem_nhds hW)).hasFDerivAt
    have hk0 : ∀ k : EE n, (Matrix.of k).IsHermitian → fderiv ℂ G W k = 0 := by
      intro k hk
      have hc : HasDerivAt (fun t : ℝ => W + (t : ℂ) • k) k 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const k).const_add W
        simpa using h1
      have hcomp := (hGd.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
      have hfun : (G ∘ fun t : ℝ => W + (t : ℂ) • k) = fun _ => G W := by
        funext t
        exact hT W hW _ (herm_Hpk_smul_left k hk t)
      rw [hfun] at hcomp
      simpa using hcomp.unique (hasDerivAt_const _ _)
    refine ContinuousLinearMap.ext fun v => ?_
    calc fderiv ℂ G W v = fderiv ℂ G W ((1 / 2 : ℂ) • (v + fun i j => star (v j i)) +
          Complex.I • ((1 / (2 * Complex.I) : ℂ) • (v - fun i j => star (v j i)))) := by
          rw [← split_re_im v]
      _ = 0 := by
          rw [map_add, hk0 _ (herm_re v), map_smul, hk0 _ (herm_im v)]
          simp
  intro W hW W' hW'
  exact convex_dom'.is_const_of_fderivWithin_eq_zero hG
    (fun x hx => by rw [fderivWithin_of_isOpen isOpen_dom' hx]; exact key x hx) hW hW'
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
private theorem exp_trace_mul_H_const_on_dom (H : EE n → ℂ) (hH : DifferentiableOn ℂ H (Dom n))
    (β : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c * c = 1) (hcs : star c = c)
    (hT : ∀ W ∈ Dom n, ∀ h : EE n, (Matrix.of h).IsHermitian →
      H (W + c • h) = Complex.exp (Complex.I * (β * Matrix.of h).trace) * H W) :
    ∀ W ∈ Dom n, ∀ W' ∈ Dom n,
      Complex.exp (-(c * Complex.I * (β * Matrix.of W).trace)) * H W =
        Complex.exp (-(c * Complex.I * (β * Matrix.of W').trace)) * H W' := by
  apply const_of_transl (fun W => Complex.exp (-(c * Complex.I * (β * Matrix.of W).trace)) * H W)
  · refine DifferentiableOn.mul ?_ hH
    apply Differentiable.differentiableOn
    have hl : Differentiable ℂ (fun W : EE n => (β * Matrix.of W).trace) := by
      simp only [Matrix.trace, Matrix.mul_apply, Matrix.of_apply, Matrix.diag]
      fun_prop
    fun_prop
  · intro W hW k hk
    have hof : Matrix.of (c • k) = c • Matrix.of k := rfl
    have hh : (Matrix.of (c • k)).IsHermitian := by
      rw [hof, Matrix.IsHermitian, Matrix.conjTranspose_smul, hcs, hk.eq]
    have hWk : W + k = W + c • (c • k) := by
      ext i j
      simp [smul_smul, hc]
    have htr : (β * Matrix.of (W + k)).trace = (β * Matrix.of W).trace + (β * Matrix.of k).trace := by
      rw [← Matrix.of_add_of, Matrix.mul_add, Matrix.trace_add]
    have htr2 : (β * Matrix.of (c • k)).trace = c * (β * Matrix.of k).trace := by
      rw [hof, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hHk : H (W + k) = Complex.exp (Complex.I * (c * (β * Matrix.of k).trace)) * H W := by
      rw [hWk, hT W hW _ hh, htr2]
    try dsimp only
    rw [hHk, htr, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem holomorphic_translation_levi : ∀ (n p q : ℕ) (e : ℤ) (φ : GR n → ℂ), IsHolW p q e φ → ∀ β : Matrix (Fin n) (Fin n) ℂ,
    (∀ (h : Matrix (Fin n) (Fin n) ℂ) (x y : GR n), h.IsHermitian → mR x = nU h →
      φ (x * y) = Complex.exp (Complex.I * (β * h).trace) * φ y) →
    ∀ (a a' : Matrix (Fin n) (Fin n) ℂ) (x y : GR n), mR x = Matrix.fromBlocks a 0 0 a' → aᴴ * β * a = β →
      φ (x * y) = F0 p q e x * φ y := by
  intro n p q e φ hφ β hβ a a' x y hx ha
  obtain ⟨H, hH, hφH⟩ := hφ
  obtain ⟨Z, hZ⟩ : ∃ Z : GR n → Matrix (Fin n) (Fin n) ℂ,
      ∀ y, Z y = if q = 0 then zOf y else -(zOf y)ᴴ := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = if q = 0 then 1 else -1 := ⟨_, rfl⟩
  have hφ' : ∀ y, φ y = F0 p q e y * H (Z y) := fun y => by rw [hZ]; exact hφH y
  have hdom : ∀ y : GR n, Z y ∈ Dom n := by
    intro y
    rw [hZ]
    split_ifs
    · exact zOf_mem' y
    · exact neg_conj_mem' (zOf_mem' y)
  have hsurj : ∀ W ∈ Dom n, ∃ y : GR n, Z y = W := by
    intro W hW
    simp only [hZ]
    split_ifs
    · exact zOf_surj' hW
    · obtain ⟨y, hy⟩ := zOf_surj' (neg_conj_mem' hW)
      refine ⟨y, ?_⟩
      rw [hy]
      simp only [Matrix.conjTranspose_neg, neg_neg, Matrix.conjTranspose_conjTranspose]
      rfl
  have hnU : ∀ (h : Matrix (Fin n) (Fin n) ℂ) (x y : GR n), h.IsHermitian → mR x = nU h →
      Z (x * y) = Z y + c • h := by
    intro h x y hh hx
    rw [hZ, hZ, hc, zOf_nU' h x y hx]
    split_ifs
    · simp
    · rw [Matrix.conjTranspose_add, hh.eq]
      simp
      abel
  have hlevi : ∀ y : GR n, Z (x * y) = a * Z y * aᴴ := by
    intro y
    rw [hZ, hZ, zOf_levi' a a' x y hx]
    split_ifs
    · rfl
    · simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hT : ∀ W ∈ Dom n, ∀ h : EE n, (Matrix.of h).IsHermitian →
      H (W + c • h) = Complex.exp (Complex.I * (β * Matrix.of h).trace) * H W := by
    intro W hW h hh
    obtain ⟨y0, hy0⟩ := hsurj W hW
    obtain ⟨x0, hx0⟩ := nU_mem' hh
    have h1 := hβ _ x0 y0 hh hx0
    rw [hφ', hφ', spherical_section_unipotent_invariant p q e _ x0 y0 hx0, hnU _ x0 y0 hh hx0] at h1
    have e0 : (W + c • h : EE n) = Z y0 + c • Matrix.of h := by
      rw [hy0]
      rfl
    rw [e0]
    apply mul_left_cancel₀ (spherical_section_ne_zero_group p q e y0)
    rw [h1, hy0]
    ring
  have hc2 : c * c = 1 := by
    rw [hc]
    split_ifs <;> norm_num
  have hcs : star c = c := by
    rw [hc]
    split_ifs <;> simp
  have hconst := exp_trace_mul_H_const_on_dom H hH β c hc2 hcs hT
  have htr : (β * (a * Z y * aᴴ)).trace = (β * Z y).trace := by
    rw [show β * (a * Z y * aᴴ) = (β * a * Z y) * aᴴ by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show aᴴ * (β * a * Z y) = (aᴴ * β * a) * Z y by simp [Matrix.mul_assoc], ha]
  have hHeq : H (a * Z y * aᴴ) = H (Z y) := by
    have h1 := hconst _ (hlevi y ▸ hdom (x * y)) _ (hdom y)
    have htr' : (β * Matrix.of (a * Z y * aᴴ)).trace = (β * Matrix.of (Z y)).trace := htr
    rw [htr'] at h1
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  rw [hφ' (x * y), hφ' y, spherical_section_levi_mul p q e a a' x y hx, hlevi y, hHeq]
  ring
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem posdef_margin {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) :
    ∃ m > 0, ∀ v : Fin n → ℂ, m * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    subst this
    simp
  · have hcpt : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
    obtain ⟨i₀⟩ := hn
    have hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty := by
      refine ⟨Pi.single i₀ 1, ?_⟩
      rw [mem_sphere_zero_iff_norm]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        by_cases h : i = i₀ <;> simp [h, Pi.single_apply]
      · simpa using norm_le_pi_norm (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) i₀
    have hcont : Continuous fun v : Fin n → ℂ => (star v ⬝ᵥ (Y *ᵥ v)).re :=
      Complex.continuous_re.comp ((continuous_id.star).dotProduct (continuous_const.matrix_mulVec continuous_id))
    obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
    have hv₀ne : v₀ ≠ 0 := by
      rintro rfl
      simp at hv₀
    have hpos : 0 < (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re := (Complex.lt_def.mp (hY.dotProduct_mulVec_pos hv₀ne)).1
    refine ⟨_, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hc0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hc0.ne']
      have h1 : (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re ≤ (star (((‖v‖⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (Y *ᵥ (((‖v‖⁻¹ : ℝ) : ℂ) • v))).re :=
        hmin hu
      rw [re_form_smul] at h1
      have h2 : ‖v‖⁻¹ ^ 2 * ‖v‖ ^ 2 = 1 := by field_simp
      calc (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * (star v ⬝ᵥ (Y *ᵥ v)).re) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (star v ⬝ᵥ (Y *ᵥ v)).re := by rw [mul_comm, ← mul_assoc, mul_comm (‖v‖ ^ 2), h2, one_mul]
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem zOf_surj_bdd' (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, Metric.closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ Metric.closedBall W₀ r, ∃ y ∈ S, zOf y = W := by
  obtain ⟨m, hm, hmarg⟩ := posdef_margin ((dom_iff W₀).mp hW₀)
  set r : ℝ := m / (2 * ((n : ℝ) ^ 2 + 1)) with hr_def
  have hr : 0 < r := by positivity
  have hnr : (n : ℝ) ^ 2 * r ≤ m / 2 := by
    rw [hr_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have key : ∀ W ∈ Metric.closedBall W₀ r, ∀ v : Fin n → ℂ, m / 2 * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (ImM W *ᵥ v)).re := by
    intro W hW v
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    have hsplit : ImM W = ImM W₀ + ImM (W - W₀) := by rw [← ImM_add]; congr 1; abel
    have h1 := hmarg v
    have h2 : ‖star v ⬝ᵥ (ImM (W - W₀) *ᵥ v)‖ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
      calc _ ≤ (n : ℝ) ^ 2 * ‖toP (ImM (W - W₀))‖ * ‖v‖ ^ 2 := norm_form_le (toP (ImM (W - W₀))) v
        _ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
            gcongr
            exact (norm_ImM_le _).trans hWd
    have h4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h2)).1
    have h5 : (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 ≤ m / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnr (sq_nonneg _)
    rw [hsplit, add_mulVec, dotProduct_add, Complex.add_re]
    linarith
  have hball : Metric.closedBall W₀ r ⊆ Dom n := fun W hW => mem_dom_of W (m / 2) (by positivity) (key W hW)
  refine ⟨r, hr, hball, ?_⟩
  set R1 : ℝ := ‖W₀‖ + r with hR1
  set Δ : ℝ := Real.sqrt ((n : ℝ) ^ 2 * R1) with hΔ
  set δ : ℝ := Real.sqrt (m / 2 / n) with hδ
  have hR1n : 0 ≤ R1 := by positivity
  set P' : Set ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ)) :=
    {p | (Matrix.of p.1)ᴴ = Matrix.of p.1} ∩ {p | Matrix.of p.2.2 * Matrix.of p.2.1 = 1} ∩
      {p | Matrix.of p.2.1 * Matrix.of p.2.2 = 1} ∩ {p | ‖p.1‖ ≤ R1} ∩ {p | ‖p.2.1‖ ≤ Δ} ∩ {p | ‖p.2.2‖ ≤ δ⁻¹}
    with hP'
  have hc1 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.1 :=
    continuous_fst
  have hc2 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.1 :=
    continuous_fst.comp continuous_snd
  have hc3 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.2 :=
    continuous_snd.comp continuous_snd
  have hclosed : IsClosed P' := by
    refine ((((( isClosed_eq hc1.matrix_conjTranspose hc1).inter (isClosed_eq (hc3.matrix_mul hc2) continuous_const)).inter
      (isClosed_eq (hc2.matrix_mul hc3) continuous_const)).inter (isClosed_le (continuous_norm.comp continuous_fst)
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hbdd : Bornology.IsBounded P' := by
    refine (Metric.isBounded_closedBall (x := 0) (r := R1 + Δ + δ⁻¹)).subset fun p hp => ?_
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, h3⟩ := hp
    simp only [Set.mem_setOf_eq] at h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
    have hδ0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  have hcpt : IsCompact P' := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  haveI : CompactSpace P' := isCompact_iff_compactSpace.mp hcpt
  let Ψ : P' → GR n := fun p => mkGR (nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2))
    (inG_nm p.2.1.1.1.1.1 p.2.1.1.1.1.2)
  have hval : Continuous fun p : P' => nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2) := by
    have g1 : Continuous fun p : P' => Matrix.of p.1.1 := hc1.comp continuous_subtype_val
    have g2 : Continuous fun p : P' => Matrix.of p.1.2.1 := hc2.comp continuous_subtype_val
    have g3 : Continuous fun p : P' => Matrix.of p.1.2.2 := hc3.comp continuous_subtype_val
    exact (continuous_const.matrix_fromBlocks g1 continuous_const continuous_const).matrix_mul
      (g2.matrix_fromBlocks continuous_const continuous_const g3.matrix_conjTranspose)
  have hΨ : Continuous Ψ := by
    refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hval, ?_⟩)
    exact ((continuous_const.matrix_mul hval.matrix_conjTranspose).matrix_mul continuous_const)
  refine ⟨Set.range Ψ, isCompact_range hΨ, fun W hW => ?_⟩
  have hY : (ImM W).PosDef := (dom_iff W).mp (hball hW)
  obtain ⟨U, d, hU, hd, hdl, haa, hab, hba⟩ := posdef_factor hY
  have hWn : ‖W‖ ≤ R1 := by
    have : ‖W‖ ≤ ‖W₀‖ + ‖W - W₀‖ := by
      calc ‖W‖ = ‖W₀ + (W - W₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    linarith
  have heig := fun j => eig_bounds hY (m / 2) R1 (by positivity) (key W hW) ((norm_ImM_le W).trans hWn) j
  have hdΔ : ∀ j, d j ≤ Δ := fun j => by
    rw [← Real.sqrt_sq (hd j).le, hdl j]
    exact Real.sqrt_le_sqrt (heig j).2
  have hdδ : ∀ j, (d j)⁻¹ ≤ δ⁻¹ := fun j => by
    have hn : (0 : ℝ) < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨j⟩
      simpa using this
    have hδpos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have : δ ≤ d j := by
      rw [← Real.sqrt_sq (hd j).le, hdl j]
      exact Real.sqrt_le_sqrt (heig j).1
    exact (inv_le_inv₀ (hd j) hδpos).mpr this
  set a : Matrix (Fin n) (Fin n) ℂ := U * diagonal (fun j => (d j : ℂ)) with ha
  set b : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => ((d j)⁻¹ : ℂ)) * star U with hb
  have hUe : ∀ i j, ‖U i j‖ ≤ 1 := fun i j => entry_norm_bound_of_unitary hU i j
  have hp : (toP (ReM W), toP a, toP b) ∈ P' := by
    refine ⟨⟨⟨⟨⟨ReM_herm W, hba⟩, hab⟩, (norm_ReM_le W).trans hWn⟩, ?_⟩, ?_⟩
    · show ‖toP a‖ ≤ Δ
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      show ‖a i j‖ ≤ Δ
      rw [ha, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd j)]
      calc ‖U i j‖ * d j ≤ 1 * d j := mul_le_mul_of_nonneg_right (hUe i j) (hd j).le
        _ ≤ Δ := by rw [one_mul]; exact hdΔ j
    · show ‖toP b‖ ≤ δ⁻¹
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun i =>
        (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun j => ?_
      show ‖b i j‖ ≤ δ⁻¹
      rw [hb, diagonal_mul, norm_mul, star_apply, norm_star]
      rw [show ‖((d i)⁻¹ : ℂ)‖ = (d i)⁻¹ by
        rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i))]]
      calc (d i)⁻¹ * ‖U j i‖ ≤ (d i)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hUe j i) (inv_nonneg.mpr (hd i).le)
        _ ≤ δ⁻¹ := by rw [mul_one]; exact hdδ i
  refine ⟨Ψ ⟨_, hp⟩, Set.mem_range_self _, ?_⟩
  show zOf (mkGR (nU (ReM W) * mab a b) (inG_nm (ReM_herm W) hba)) = W
  rw [zOf_nm (ReM_herm W) hab hba, haa, ReM_ImM]
  rfl
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}
theorem bmap_local (q : ℕ) (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ closedBall W₀ r, ∃ y ∈ S, (bmap q y : Fin n → Fin n → ℂ) = W := by
  by_cases hq : q = 0
  · obtain ⟨r, hr, hsub, S, hS, hcov⟩ := zOf_surj_bdd' W₀ hW₀
    refine ⟨r, hr, hsub, S, hS, fun W hW => ?_⟩
    obtain ⟨y, hy, hyW⟩ := hcov W hW
    refine ⟨y, hy, ?_⟩
    unfold bmap
    rw [if_pos hq]
    exact hyW
  · obtain ⟨r, hr, hsub, S, hS, hcov⟩ := zOf_surj_bdd' (negConj W₀) (negConj_mem hW₀)
    have key : ∀ W ∈ closedBall W₀ r, negConj W ∈ closedBall (negConj W₀) r := by
      intro W hW
      rw [mem_closedBall, dist_eq_norm] at hW ⊢
      exact (norm_negConj_sub W W₀).trans hW
    refine ⟨r, hr, fun W hW => ?_, S, hS, fun W hW => ?_⟩
    · have h := negConj_mem (hsub (key W hW))
      rwa [negConj_negConj] at h
    · obtain ⟨y, hy, hyW⟩ := hcov (negConj W) (key W hW)
      refine ⟨y, hy, ?_⟩
      unfold bmap
      rw [if_neg hq, hyW]
      funext i j
      show -star (negConj W j i) = W i j
      simp [negConj]
end PositivityTheory.SiegelWeilFormula.Holtb
end
end
section
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}
theorem continuous_weight_factor (p q : ℕ) (e : ℤ) : Continuous (F0 p q e : GR n → ℂ) := by
  have hd : Continuous fun y : GR n => (mR y).det := continuous_mR.matrix_det
  have hb1 : Continuous fun y : GR n => toBlocks₂₁ (mR y) := continuous_toBlocks₂₁.comp continuous_mR
  have hb2 : Continuous fun y : GR n => toBlocks₂₂ (mR y) := continuous_toBlocks₂₂.comp continuous_mR
  have h1 : Continuous fun y : GR n => (u1 (mR y)).det := by
    unfold u1
    exact (((continuous_const (y := Complex.I)).smul hb1).add hb2).matrix_det
  have h2 : Continuous fun y : GR n => (u2 (mR y)).det := by
    unfold u2
    exact ((((continuous_const (y := Complex.I)).smul hb1).neg).add hb2).matrix_det
  have hne := spherical_section_ne_zero_group (n := n) p q e
  simp only [F0, f0] at hne ⊢
  exact (hd.zpow₀ e fun y => zpow_cond (left_ne_zero_of_mul (hne y))).mul
    ((h1.zpow₀ _ fun y => zpow_cond (left_ne_zero_of_mul (right_ne_zero_of_mul (hne y)))).mul
      (h2.zpow₀ _ fun y => zpow_cond (right_ne_zero_of_mul (right_ne_zero_of_mul (hne y)))))
end PositivityTheory.SiegelWeilFormula.Holtb
end
end
section
noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped ComplexOrder
namespace PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
theorem holomorphic_average_uniform : ∀ (n p q : ℕ) (e : ℤ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ι : GR n →* G),
    Continuous ι →
    ∀ A : G → ℂ, Continuous A → (∀ g, IsHolW p q e fun y => A (g * ι y)) →
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (c : X → G) (u : X → ℂ) (C : Set G), IsCompact C →
      (∀ x, c x ∈ C) → (∀ x, ‖u x‖ ≤ 1) → (∀ y, AEStronglyMeasurable (fun x => A (c x * ι y) * u x) ν) →
      IsHolW p q e fun y => ∫ x, A (c x * ι y) * u x ∂ν := by
  intro n p q e G _ _ _ ι hι A hA hhol X _ ν _ c u C hC hcC hu hmeas
  choose H hHd hHe using hhol
  have hHe' : ∀ g y, A (g * ι y) = F0 p q e y * H g (bmap q y) := hHe
  have hval : ∀ g y, H g (bmap q y) = A (g * ι y) / F0 p q e y := by
    intro g y
    rw [hHe' g y]
    exact (mul_div_cancel_left₀ _ (spherical_section_ne_zero_group p q e y)).symm
  set f : X → (Fin n → Fin n → ℂ) → ℂ := fun x W => H (c x) W * u x with hf
  refine ⟨fun W => ∫ x, f x W ∂ν, ?_, ?_⟩
  · refine differentiableOn_integral_of_bdd (U := Dom n) isOpen_dom' f (fun x => (hHd (c x)).mul_const _) ?_ ?_
    · intro W hW
      obtain ⟨y, hy⟩ := bmap_surj q hW
      have h : (fun x => f x W) = fun x => (A (c x * ι y) * u x) * (F0 p q e y)⁻¹ := by
        funext x
        simp only [hf]
        rw [← hy, hval, div_eq_mul_inv]
        ring
      rw [h]
      exact (hmeas y).mul_const _
    · intro W₀ hW₀
      obtain ⟨r, hr, hsub, S, hS, hSW⟩ := bmap_local q W₀ hW₀
      obtain ⟨K, hK⟩ := (hC.prod hS).exists_bound_of_continuousOn
        ((hA.comp (continuous_fst.mul (hι.comp continuous_snd))).continuousOn)
      obtain ⟨y₀, hy₀S, -⟩ := hSW W₀ (mem_closedBall_self hr.le)
      obtain ⟨ym, hymS, hymin⟩ := hS.exists_isMinOn ⟨y₀, hy₀S⟩ (continuous_weight_factor p q e).norm.continuousOn
      have hm : 0 < ‖F0 p q e ym‖ := norm_pos_iff.2 (spherical_section_ne_zero_group p q e ym)
      refine ⟨r, hr, K / ‖F0 p q e ym‖, ball_subset_closedBall.trans hsub, fun x W hW => ?_⟩
      obtain ⟨y, hyS, hy⟩ := hSW W (ball_subset_closedBall hW)
      have hAy : ‖A (c x * ι y)‖ ≤ K := hK (c x, y) ⟨hcC x, hyS⟩
      have hmy : ‖F0 p q e ym‖ ≤ ‖F0 p q e y‖ := hymin hyS
      have hK0 : 0 ≤ K := (norm_nonneg _).trans hAy
      have hfx : ‖f x W‖ = ‖A (c x * ι y)‖ / ‖F0 p q e y‖ * ‖u x‖ := by
        simp only [hf]
        rw [← hy, hval, norm_mul, norm_div]
      rw [hfx]
      calc ‖A (c x * ι y)‖ / ‖F0 p q e y‖ * ‖u x‖ ≤ K / ‖F0 p q e ym‖ * 1 := by
            apply mul_le_mul _ (hu x) (norm_nonneg _) (by positivity)
            exact div_le_div₀ hK0 hAy hm hmy
        _ = K / ‖F0 p q e ym‖ := mul_one _
  · intro y
    show _ = F0 p q e y * ∫ x, f x (bmap q y) ∂ν
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf]
    rw [hHe' (c x) y]
    ring
end PositivityTheory.SiegelWeilFormula.Holtb
end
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
open Matrix Metric Set Filter Topology MeasureTheory
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
theorem solution : HolT := by
  exact ⟨holomorphic_translation_levi, holomorphic_average_uniform⟩
