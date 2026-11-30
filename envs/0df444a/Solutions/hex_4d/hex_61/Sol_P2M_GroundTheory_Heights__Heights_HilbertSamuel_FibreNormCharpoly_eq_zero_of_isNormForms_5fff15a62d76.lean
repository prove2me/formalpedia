-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_eq_zero_of_isNormForms_5fff15a62d76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:10.84183+00:00
-- url     : https://prove2.me/submissions/2b850862-8c3e-4328-8703-091a49698d6d

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Theorems.hex_6e.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormCharpoly
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormCharpoly
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    [CharZero Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} {L : Fin (D + 1) → MRing ι} {m : ℕ} {s : Ω}
    {c : ℕ → MvPolynomial (Fin (D + 1)) ℚ} (σ : Ω →+* Ω) (μ : Ω) (hμ0 : μ ≠ 0)
    (hL : ∀ j, σ (aeval y (L j)) = μ * aeval y (L j)) (hμ : ∀ d, 0 < d → μ ^ d ≠ 1) (hm : 0 < m)
    (h : IsNormForms y L m s c) : s = 0 := by
  classical
  obtain ⟨hfd, hc0, hhom, hcp⟩ := h
  set P := pullField y L with hP
  set n := Module.finrank P Ω with hn

  have hfix : ∀ x ∈ P, σ x = x := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, j, hj, rfl⟩ := hx
      rw [map_div₀, hL, hL, mul_div_mul_left _ _ hμ0]
    | algebraMap r => exact σ.toRatAlgHom.commutes r
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  set v : ℕ → Ω := fun i => aeval (fun j => aeval y (L j)) (c i) with hv

  have hσv : ∀ i ≤ n, σ (v i) = μ ^ (i * m) * v i := by
    intro i hi
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (fun j => aeval y (L j)) σ.toRatAlgHom) (c i)
    simp only [AlgHom.comp_apply] at h1
    change σ (v i) = _ at h1
    rw [h1]
    change aeval (fun j => σ (aeval y (L j))) (c i) = _
    simp only [hL]
    exact aeval_mul_of_isHomogeneous (hhom i hi) μ _

  have hcoeff : ∀ i ≤ n,
      ((LinearMap.charpoly (Algebra.lmul P Ω s)).map (algebraMap P Ω)).coeff (n - i) = v i := by
    intro i hi
    rw [hcp, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro b hb hbi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have := Finset.mem_range.mp hb
      omega
    · intro hi'
      exact absurd (Finset.mem_range.mpr (by omega)) hi'
  have hzero : ∀ i, 1 ≤ i → i ≤ n → v i = 0 := by
    intro i h1 hi
    have hfixv : σ (v i) = v i := by
      rw [← hcoeff i hi, Polynomial.coeff_map]
      exact hfix _ (SetLike.coe_mem _)
    rw [hσv i hi] at hfixv
    have hne : μ ^ (i * m) - 1 ≠ 0 := sub_ne_zero.mpr (hμ _ (Nat.mul_pos (by omega) hm))
    have : (μ ^ (i * m) - 1) * v i = 0 := by rw [sub_mul, hfixv, one_mul, sub_self]
    exact (mul_eq_zero.mp this).resolve_left hne

  have hX : (LinearMap.charpoly (Algebra.lmul P Ω s)).map (algebraMap P Ω) =
      (Polynomial.X ^ n : Polynomial P).map (algebraMap P Ω) := by
    rw [hcp, Finset.sum_eq_single 0]
    · have : v 0 = 1 := by simp [hv, hc0]
      change Polynomial.C (v 0) * _ = _
      rw [this, Polynomial.map_pow, Polynomial.map_X]
      simp
    · intro b hb hb0
      change Polynomial.C (v b) * _ = 0
      rw [hzero b (by omega) (by have := Finset.mem_range.mp hb; omega), map_zero, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hchar : LinearMap.charpoly (Algebra.lmul P Ω s) = Polynomial.X ^ n :=
    Polynomial.map_injective _ (algebraMap P Ω).injective hX

  have hCH := LinearMap.aeval_self_charpoly (Algebra.lmul P Ω s)
  rw [hchar, Polynomial.aeval_X_pow, ← map_pow] at hCH
  have h1 := LinearMap.congr_fun hCH 1
  change s ^ n * 1 = 0 at h1
  rw [mul_one] at h1
  exact (pow_eq_zero_iff'.mp h1).1
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormCharpoly
