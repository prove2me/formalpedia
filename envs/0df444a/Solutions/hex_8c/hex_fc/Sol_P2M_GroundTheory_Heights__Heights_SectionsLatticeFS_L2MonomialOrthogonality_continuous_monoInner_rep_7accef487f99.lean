-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:40:47.695218+00:00
-- url     : https://prove2.me/submissions/915cde2a-b7ba-416f-be95-f8b47dea1590

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_28.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_mk_b2ae4927d8c8
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f
import Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a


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
theorem _root_.solution {n : ℕ} {a b : Fin (N + 1) →₀ ℕ} (ha : a.degree = n)
    (hb : b.degree = n) : Continuous fun x : CP N => monoInner n a b x.rep := by
  rw [ProjTopology.continuous_iff]
  have : (fun x : CP N => monoInner n a b x.rep) ∘ Projectivization.mk' ℂ =
      fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => monoInner n a b v.1 := by
    funext ⟨v, hv⟩
    exact monoInner_mk ha hb v hv
  rw [this]
  have hc : Continuous fun v : Fin (N + 1) → ℂ => norm2 v :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      (continuous_norm.comp (continuous_apply j)).pow 2)
  unfold monoInner
  refine Continuous.div ?_ ?_ ?_
  · exact (Complex.continuous_conj.comp ((continuous_eval _).comp continuous_subtype_val)).mul
      ((continuous_eval _).comp continuous_subtype_val)
  · exact Complex.continuous_ofReal.comp ((hc.comp continuous_subtype_val).pow _)
  · intro v
    exact_mod_cast (pow_pos (euclideanNorm_pos v.2) _).ne'
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
