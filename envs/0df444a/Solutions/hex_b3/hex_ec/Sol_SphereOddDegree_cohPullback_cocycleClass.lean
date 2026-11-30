-- Prove2me | solution 1 for SphereOddDegree.cohPullback_cocycleClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:32:06.400951+00:00
-- url     : https://prove2.me/submissions/71951cc4-fe29-47a3-af6f-d4d062f5dcf6

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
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
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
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



set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) (hφ : cochainCoboundary (ZMod 2) Y n φ = 0) :
    (cohPullback f n).hom (cocycleClass Y n φ hφ)
      = cocycleClass X n (cochainPullback f n φ) (cochainPullback_cocycle f n φ hφ) := by
  have hnat := HomologicalComplex.homologyπ_naturality ((singularCochainComplexZMod2).map f.op) n
  have hnat_app := congrArg (fun (g : (cochainCxZMod2 Y).cycles n ⟶ (cochainCxZMod2 X).homology n) =>
      g.hom ((cochainCxZMod2 Y).cyclesMk φ (n + 1) (cochainCx_next n) hφ)) hnat
  dsimp at hnat_app
  have h_cyc : (HomologicalComplex.cyclesMap ((singularCochainComplexZMod2).map f.op) n).hom
      ((cochainCxZMod2 Y).cyclesMk φ (n + 1) (cochainCx_next n) hφ)
      = (cochainCxZMod2 X).cyclesMk (cochainPullback f n φ) (n + 1) (cochainCx_next n) (cochainPullback_cocycle f n φ hφ) := by
    apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles n)).1 inferInstance
    have h1 : ((cochainCxZMod2 X).iCycles n).hom
        ((HomologicalComplex.cyclesMap ((singularCochainComplexZMod2).map f.op) n).hom
          ((cochainCxZMod2 Y).cyclesMk φ (n + 1) (cochainCx_next n) hφ))
        = cochainPullback f n φ := by
      have hcyc := HomologicalComplex.cyclesMap_i ((singularCochainComplexZMod2).map f.op) n
      have hcyc_app := congrArg (fun (g : (cochainCxZMod2 Y).cycles n ⟶ (cochainCxZMod2 X).X n) =>
          g.hom ((cochainCxZMod2 Y).cyclesMk φ (n + 1) (cochainCx_next n) hφ)) hcyc
      dsimp at hcyc_app
      have h_mk := (cochainCxZMod2 Y).i_cyclesMk φ (n + 1) (cochainCx_next n) hφ
      exact hcyc_app.trans (congrArg (fun x => (((singularCochainComplexZMod2).map f.op).f n).hom x) h_mk)
    have h2 := (cochainCxZMod2 X).i_cyclesMk (cochainPullback f n φ) (n + 1) (cochainCx_next n) (cochainPullback_cocycle f n φ hφ)
    exact h1.trans h2.symm
  have h_res := congrArg (fun c => ((cochainCxZMod2 X).homologyπ n).hom c) h_cyc
  exact hnat_app.trans h_res
end SphereOddDegree
