-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:29.625776+00:00
-- url     : https://prove2.me/submissions/79749c31-67ee-4641-b29c-2c5ae2a643a6

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.PullbackElimination
theorem _root_.solution {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {g : MRing ι'} {d : K' → ℕ}
    (c : ∀ k', ι' k') {r : ℕ} {a : ℕ → MRing ι}
    (hE : ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P')
    {z' : (Σ k', ι' k') → ℂ} (hz' : z' ∈ mcPts P') (hgz : eval z' (map (Int.castRingHom ℂ) g) = 0)
    (hz : ∀ k', z' ⟨k', c k'⟩ ≠ 0) :
    eval (fun p => z' (v p)) (map (Int.castRingHom ℂ) (a 0)) = 0 := by
  have h0 := hz'.2 _ hE
  rw [Finset.sum_range_succ'] at h0
  simp only [map_add, map_sum, map_mul, map_pow, hgz, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, pow_zero, one_mul, Nat.sub_zero] at h0
  have hT : eval z' (map (Int.castRingHom ℂ) (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k')) ≠ 0 := by
    rw [map_prod, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k' _ => by
      rw [map_pow, map_pow, map_X, eval_X]
      exact pow_ne_zero _ (hz k')
  rcases mul_eq_zero.mp h0 with h | h
  · rw [map_rename, eval_rename] at h
    exact h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hT
end GroundTheory.Heights₂.Heights.Inter.PullbackElimination
