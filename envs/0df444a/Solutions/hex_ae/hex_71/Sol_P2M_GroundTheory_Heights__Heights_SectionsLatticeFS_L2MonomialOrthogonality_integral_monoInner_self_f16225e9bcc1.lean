-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_self_f16225e9bcc1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:34:51.998371+00:00
-- url     : https://prove2.me/submissions/286fc789-b31a-405c-99dd-f1cb2c813e40

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_99.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
import Theorems.hex_e6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
theorem _root_.solution (a : Fin (N + 1) →₀ ℕ) :
    ∫ x, monoInner a.degree a a x.rep ∂CP.fsMeasure N =
      (((∏ i, ((a i).factorial : ℝ)) * N.factorial / (a.degree + N).factorial : ℝ) : ℂ) := by
  have hpt : ∀ v : CP N, monoInner a.degree a a v.rep =
      ((CP.fsNormPoly a.degree (monomial a (1 : ℂ)) v ^ 2 : ℝ) : ℂ) := fun v => by
    have e := Complex.conj_mul' (eval v.rep (monomial a (1 : ℂ)))
    unfold monoInner CP.fsNormPoly
    push_cast
    rw [div_pow, ← e]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
  congr 1
  change CP.sectionL2NormSq (N := N) a.degree (monomial a (1 : ℂ)) = _
  rw [← CP.fubiniStudy_l2Norm_sq_eq, CP.fubiniStudy_l2Norm_monomial_sq]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
