-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_active_vertex_and_coefficient_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:38.685274+00:00
-- url     : https://prove2.me/submissions/cde95cc6-a0cb-43b1-a9ca-07a980255ccf

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_16.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_mem_prefixSet
import Theorems.hex_69.hex_e0.Thm_SphereOddDegree_AffineBarycentricSubdivision_card_prefixSet
import Theorems.hex_60.hex_92.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_apply
import Theorems.hex_92.hex_ca.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_eq_of_affineSubdivMap_eq_of_pos
import Theorems.hex_1c.hex_ed.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_active_coefficient_eq
import Theorems.hex_ec.hex_01.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_pos_of_mem_prefix
import Theorems.hex_87.hex_74.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_eq_of_vertex_eq_on_support
import Theorems.hex_fc.hex_fd.Thm_NRR_AffineSubdivisionDeterminant_iterVertexMatrix_zero
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_f2.hex_bb.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_succ
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_a2.hex_67.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_vertex
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] NRR.AffineSubdivisionDeterminant.iterVertexMatrix_zero
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mem_prefixSet
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.card_prefixSet

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n N : Nat)
    (rho sigma : Fin N → Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineCompMap n N rho x = affineCompMap n N sigma y)
    (r : Fin (n + 1)) (hr : 0 < x r) :
    affineCompMap n N rho (stdSimplex.vertex (S := Real) r) =
        affineCompMap n N sigma (stdSimplex.vertex (S := Real) r) ∧
      y r = x r := by
  induction N generalizing x y r with
  | zero =>
      have hbase : x = y := by simpa using hxy
      constructor
      · simp
      · simpa [hbase]
  | succ N ih =>
      let rho0 : Fin N → Equiv.Perm (Fin (n + 1)) := fun i => rho i.castSucc
      let sigma0 : Fin N → Equiv.Perm (Fin (n + 1)) := fun i => sigma i.castSucc
      let pi : Equiv.Perm (Fin (n + 1)) := rho (Fin.last N)
      let tau : Equiv.Perm (Fin (n + 1)) := sigma (Fin.last N)
      let u : Delta n := affineSubdivMap n pi x
      let v : Delta n := affineSubdivMap n tau y
      have houter : affineCompMap n N rho0 u = affineCompMap n N sigma0 v := by
        simpa [affineCompMap_succ, rho0, sigma0, pi, tau, u, v] using hxy
      have huv : u = v := by
        apply stdSimplex.ext
        funext i
        by_cases hui : u i = 0
        · have hvi : v i = 0 := by
            by_contra hvi
            have hvpos : 0 < v i :=
              lt_of_le_of_ne (stdSimplex.zero_le v i) (Ne.symm hvi)
            have hrec := ih (rho := sigma0) (sigma := rho0)
              (x := v) (y := u) (r := i) houter.symm hvpos
            apply hvi
            rw [← hrec.2]
            exact hui
          simp [hui, hvi]
        · have hupos : 0 < u i :=
            lt_of_le_of_ne (stdSimplex.zero_le u i) (Ne.symm hui)
          have hrec := ih (rho := rho0) (sigma := sigma0)
            (x := u) (y := v) (r := i) houter hupos
          exact hrec.2.symm
      have hprefix : prefixBarycenter n pi r = prefixBarycenter n tau r :=
        prefixBarycenter_eq_of_affineSubdivMap_eq_of_pos
          n pi tau x y huv r hr
      have hcoeff : y r = x r :=
        affineSubdivMap_active_coefficient_eq n pi tau x y huv r hr
      have hvertexSupport : ∀ i : Fin (n + 1),
          prefixBarycenter n pi r i ≠ 0 →
          affineCompMap n N rho0 (stdSimplex.vertex (S := Real) i) =
            affineCompMap n N sigma0 (stdSimplex.vertex (S := Real) i) := by
        intro i hi
        have himem : i ∈ prefixSet n pi r := by
          by_contra hnot
          have hz : prefixBarycenter n pi r i = 0 := by
            simp [prefixBarycenter_apply, hnot]
          exact hi hz
        have hui : 0 < u i := by
          exact affineSubdivMap_pos_of_mem_prefix n pi x r i hr himem
        exact (ih (rho := rho0) (sigma := sigma0)
          (x := u) (y := v) (r := i) houter hui).1
      have hsame :
          affineCompMap n N rho0 (prefixBarycenter n pi r) =
            affineCompMap n N sigma0 (prefixBarycenter n pi r) :=
        affineCompMap_eq_of_vertex_eq_on_support
          n N rho0 sigma0 (prefixBarycenter n pi r) hvertexSupport
      have hfinalVertex :
          affineCompMap n N rho0 (prefixBarycenter n pi r) =
            affineCompMap n N sigma0 (prefixBarycenter n tau r) := by
        simpa [hprefix] using hsame
      constructor
      · simpa [affineCompMap_succ, rho0, sigma0, pi, tau,
          affineSubdivContinuousMap_apply, affineSubdivMap_vertex] using hfinalVertex
      · exact hcoeff
end SphereOddDegree.AffineBarycentricSubdivision
