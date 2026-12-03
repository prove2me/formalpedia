-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:46.500148+00:00
-- url     : https://prove2.me/submissions/faae599c-cf75-4cef-a069-fcdf360a1059

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_07.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41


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
theorem _root_.solution {n : ℕ} {a b : Fin (N + 1) →₀ ℕ} (ha : a.degree = n) (hb : b.degree = n)
    (t : ℂ) (ht : t ≠ 0) (v : Fin (N + 1) → ℂ) :
    monoInner n a b (t • v) = monoInner n a b v := by
  have hea : eval (t • v) (monomial a (1 : ℂ)) = t ^ n * eval v (monomial a 1) :=
    evalAt_smul (RingHom.id ℂ) (isHomogeneous_monomial 1 ha) t v
  have heb : eval (t • v) (monomial b (1 : ℂ)) = t ^ n * eval v (monomial b 1) :=
    evalAt_smul (RingHom.id ℂ) (isHomogeneous_monomial 1 hb) t v
  have htn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ht).ne'
  have e : starRingEnd ℂ t ^ n * t ^ n = ((‖t‖ : ℂ) ^ 2) ^ n := by
    rw [← mul_pow, Complex.conj_mul']
  unfold monoInner
  rw [hea, heb, euclideanNorm_smul, map_mul, map_pow]
  push_cast
  calc _ = (starRingEnd ℂ t ^ n * t ^ n) * (starRingEnd ℂ (eval v (monomial a (1 : ℂ))) *
        eval v (monomial b (1 : ℂ))) / (((‖t‖ : ℂ) ^ 2) ^ n * (norm2 v : ℂ) ^ (2 * n)) := by ring
    _ = _ := by rw [e, mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ htn))]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
