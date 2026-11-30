-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.dS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:00:07.638447+00:00
-- url     : https://prove2.me/submissions/062c49d9-9636-4cf6-a477-99173fe0c8fa

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
import Theorems.hex_03.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_inG_conj_K
import Theorems.hex_4c.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_Kset_mul_conj
import Theorems.hex_b0.hex_44.Thm_Formalism_REAL_f1alg_exp_inUJ
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_f8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_dS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
private lemma exp_real_smul_mem_UJset_of_inG {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ UJset ε := by
  have h : inG ε ((t : ℂ) • X) := by
    unfold inG at hX ⊢
    have e : ((t : ℂ) • X)ᴴ = (t : ℂ) • Xᴴ := by
      rw [Matrix.conjTranspose_smul]
      congr 1
      exact Complex.conj_ofReal t
    rw [e, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  exact Formalism.REAL.f1alg_exp_inUJ ε _ h
end ReciprocityTheory.ChartRestriction.DS.DecInf
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {k X : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (hX : inG ε X)
    {v : H} (hv : IsSmoothVecU ε σ v) : dS σ X (σ k v) = σ k (dS σ (kᴴ * X * k) v) := by
  obtain ⟨hu, hu'⟩ := Kset_mul_conj hk
  have hinv : k⁻¹ = kᴴ := Matrix.inv_eq_left_inv hu'
  have hunit : IsUnit k := (Matrix.isUnit_iff_isUnit_det k).mpr (Matrix.isUnit_det_of_left_inverse hu')
  have hkU : k ∈ UJset ε := by
    show kᴴ * Jm ε * k = Jm ε
    rw [Matrix.mul_assoc, ← hk.2, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  have hY : inG ε (kᴴ * X * k) := inG_conj_K hk hX
  have hfun : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (σ k v)) =
      fun t : ℝ => σ k (σ (NormedSpace.exp ((t : ℂ) • (kᴴ * X * k))) v) := by
    funext t
    have he : NormedSpace.exp ((t : ℂ) • X) * k = k * NormedSpace.exp ((t : ℂ) • (kᴴ * X * k)) := by
      have h1 : (t : ℂ) • (kᴴ * X * k) = k⁻¹ * ((t : ℂ) • X) * k := by
        rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, Matrix.exp_conj' k _ hunit, hinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
        Matrix.one_mul]
    rw [← ContinuousLinearMap.comp_apply, ← hσ.1.2 _ (exp_real_smul_mem_UJset_of_inG hX t) _ hkU, he,
      hσ.1.2 _ hkU _ (exp_real_smul_mem_UJset_of_inG hY t), ContinuousLinearMap.comp_apply]
  have hd := hasDerivAt_dS hσ hY hv
  have hd2 : HasDerivAt (fun t : ℝ => σ k (σ (NormedSpace.exp ((t : ℂ) • (kᴴ * X * k))) v))
      (σ k (dS σ (kᴴ * X * k) v)) 0 :=
    ((σ k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [show dS σ X (σ k v) = deriv (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (σ k v)) 0 from rfl,
    hfun]
  exact hd2.deriv
end ReciprocityTheory.ChartRestriction.DS.DecInf
