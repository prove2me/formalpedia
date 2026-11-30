-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:04.961977+00:00
-- url     : https://prove2.me/submissions/dad16f82-230e-4639-8ad4-bfa342762d3e

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
theorem _root_.solution (y w : (Σ k, ι k) → Ω) (k₀ : K) (z : Ω)
    (hw : ∀ i, w ⟨k₀, i⟩ * z = y ⟨k₀, i⟩) {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d)
    (hd : ∀ k, k ≠ k₀ → d k = 0) : aeval w f * z ^ d k₀ = aeval y f := by
  classical
  conv_rhs => rw [f.as_sum]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc]
  congr 1
  have hsum : ∑ p, m p = d k₀ := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
    · exact hf m hm k₀
    · intro k _ hk
      rw [hf m hm k, hd k hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzero : ∀ p : Σ k, ι k, p.1 ≠ k₀ → m p = 0 := by
    intro p hp
    have h1 := hf m hm p.1
    rw [hd _ hp] at h1
    exact (Finset.sum_eq_zero_iff.mp h1) p.2 (Finset.mem_univ _)
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    ← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← mul_pow]
  by_cases hp : p.1 = k₀
  · obtain ⟨k, i⟩ := p
    simp only at hp
    subst hp
    rw [hw i]
  · rw [hzero p hp, pow_zero, pow_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
