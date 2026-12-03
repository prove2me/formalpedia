-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_monomial_2469c9e136c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:53.045412+00:00
-- url     : https://prove2.me/submissions/53e2bfaf-3b9f-4fcf-bd43-d25557e2b5ef

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_ea.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_eq_f2d29bcb87f8
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_33.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalFibre_tmul_09474289dc0e
import Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
theorem _root_.solution (h : FSCoord.Statement.{0}) {K : Type} [Field K] [NumberField K]
    {N : ℕ} (σ : K →+* ℂ) (a b : Fin (N + 1) →₀ ℕ) (hb : b.degree = a.degree)
    (x : (self (𝓞 K) N).complexPoints (intEmb σ)) :
    fsFibreInner a.degree x
        ((self (𝓞 K) N).evalFibre (twistN (𝓞 K) N a.degree) σ x
          ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] polySection (monomial_mem_grading (A := 𝓞 K) a rfl)))
        ((self (𝓞 K) N).evalFibre (twistN (𝓞 K) N a.degree) σ x
          ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] polySection (monomial_mem_grading (A := 𝓞 K) b hb))) =
      L2MonomialOrthogonality.monoInner a.degree a b x.1.rep := by
  rw [evalFibre_tmul, evalFibre_tmul, map_one, one_smul, one_smul, fsFibreInner_eq]
  have hca := h (𝓞 K) N a.degree (intEmb σ) _ (monomial_mem_grading (A := 𝓞 K) a rfl) x
    (CP.chartIndex x.1) (rep_chartIndex_ne_zero x.1)
  have hcb := h (𝓞 K) N a.degree (intEmb σ) _ (monomial_mem_grading (A := 𝓞 K) b hb) x
    (CP.chartIndex x.1) (rep_chartIndex_ne_zero x.1)
  change fsFrameCoord _ _ x _ * _ = _ at hca hcb
  have ev : ∀ m : Fin (N + 1) →₀ ℕ, evalAt (intEmb σ) x.1.rep (monomial m (1 : 𝓞 K)) =
      eval x.1.rep (monomial m (1 : ℂ)) := fun m => by
    simp [evalAt, eval₂_monomial, eval_monomial]
  rw [ev] at hca hcb
  set vj := x.1.rep (CP.chartIndex x.1)
  have hn : (norm2 x.1.rep : ℂ) ≠ 0 := by exact_mod_cast (euclideanNorm_pos x.1.rep_nonzero).ne'
  have e : starRingEnd ℂ vj ^ a.degree * vj ^ a.degree = ((‖vj‖ : ℂ) ^ 2) ^ a.degree := by
    rw [← mul_pow, Complex.conj_mul']
  rw [L2MonomialOrthogonality.monoInner, ← hca, ← hcb]
  push_cast
  rw [map_mul, map_pow]
  linear_combination (-(starRingEnd ℂ (fsFrameCoord a.degree (intEmb σ) x
    ((self (𝓞 K) N).evalGlobalSection (twistN (𝓞 K) N a.degree) x
      (polySection (monomial_mem_grading (A := 𝓞 K) a rfl)))) *
    fsFrameCoord a.degree (intEmb σ) x ((self (𝓞 K) N).evalGlobalSection (twistN (𝓞 K) N a.degree) x
      (polySection (monomial_mem_grading (A := 𝓞 K) b hb))) /
      (norm2 x.1.rep : ℂ) ^ (2 * a.degree))) * e
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
