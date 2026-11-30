-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:44.616241+00:00
-- url     : https://prove2.me/submissions/183e18f9-8cab-491d-87a7-516f99ae6ef7

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_b4.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) :
    (subst M c j₀).toRingHom.comp (linPointMap α M) = linPointMap α (cutForms M c j₀) := by
  apply ringHom_int_ext
  rintro ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, t⟩
  · simp [linPointMap, subst]
  · simp only [linPointMap, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_sum, map_mul, subst, aeval_X, aeval_C, algebraMap_eq, Option.elim]
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, cutForms, map_sub, map_mul,
      sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, mul_assoc]
    ring
end GroundTheory.Heights₂.Heights.LinearPrimeSection
