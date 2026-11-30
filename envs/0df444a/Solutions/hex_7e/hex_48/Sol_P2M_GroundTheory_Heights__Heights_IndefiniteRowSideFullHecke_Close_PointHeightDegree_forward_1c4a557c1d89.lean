-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_PointHeightDegree_forward_1c4a557c1d89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:48.178794+00:00
-- url     : https://prove2.me/submissions/f772e7c6-07c3-46eb-b3f1-7ad44bd54c42

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_5a.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LineDegreeBundleStatement
import Definitions.hex_ee.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms
import Theorems.hex_d5.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67
import Theorems.hex_58.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace PointHeightDegree
theorem _root_.solution (hL : LineDegreeBundle.Statement) :
    GroundTheory.Heights₂.Heights.PointHeightDegree.Statement → _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.PointHeightDegree.Statement := by
  intro hA K _ _ d om i N e H hH hc A hdeg hmet K' _ _ _ E φ hE ψ v hv
  obtain _ | r := i
  · exact absurd (funext fun j ↦ j.elim0) hv
  obtain _ | e' := d
  · exact absurd (om.repr.injective (Subsingleton.elim _ _) : (1 : 𝓞 K) = 0) one_ne_zero
  let F := stdLatticeWith K (r + 1) H hH hc
  have hv' : (fun j ↦ (v j : K')) ≠ 0 := fun h ↦ hv (funext fun j ↦ by
    simpa using congrFun h j)
  have h := (hA K r N F (pairForms om e) (isDualBasis_pairForms om e)).2 A (funext hdeg)
    (fun σ w hw ↦ by rw [latticePoint_pairForms]; exact hmet σ w hw) K' (fun j ↦ (v j : K')) hv' ψ
  rw [latticePoint_pairForms] at h
  rw [hL K (r + 1) F rfl K' E φ hE v hv]
  have hpt : (fun (_ : Unit) (t : Fin (N + 1)) ↦ (ψ.comp (algebraMap K K')) (om (e.symm t).1 : K) *
      ψ (v (e.symm t).2 : K')) =
      fun _ t ↦ ψ (algebraMap K K' (om (e.symm t).1 : K) * (v (e.symm t).2 : K')) := by
    funext _ t
    simp
  rw [hpt] at h
  linarith
end PointHeightDegree
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
