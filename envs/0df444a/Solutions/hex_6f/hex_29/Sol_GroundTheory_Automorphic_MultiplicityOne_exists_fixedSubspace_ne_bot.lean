-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.exists_fixedSubspace_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:26:21.86579+00:00
-- url     : https://prove2.me/submissions/22688393-25a7-4b74-9e86-ea2343c2c6d8

import Mathlib
import Definitions.hex_56.hex_e8.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FinitePart
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Theorems.hex_44.hex_d3.Thm_GroundTheory_Automorphic_MultiplicityOne_map_integrated_of_left_invariant
import Theorems.hex_c4.hex_e5.Thm_GroundTheory_Automorphic_MultiplicityOne_IsSmoothTest_exists_finOne_mul
import Theorems.hex_39.hex_ef.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_isSmoothTest_near
import Theorems.hex_5f.hex_7c.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_eq_finOne
import Theorems.hex_13.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_exists_integrated_ne_zero
import Theorems.hex_32.hex_de.Thm_GroundTheory_Automorphic_UnitaryRep_integrated_eq_zero_of_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (hσ : σ.IsIrreducible) :
    ∃ (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))),
      fixedSubspace σ (openSubgroupOf U hU : Subgroup (AdelicGLn.FiniteAdelicGL K n)) ≠ ⊥ := by
  have := hσ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨g, hg⟩ := UnitaryRep.exists_integrated_ne_zero σ μ hv
  obtain ⟨f, hf, hfv⟩ : ∃ f, IsSmoothTest f ∧ σ.integrated μ (UnitaryRep.ccToL1 μ f) v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (UnitaryRep.integrated_eq_zero_of_dense σ μ IsSmoothTest
      (fun g' ε hε => exists_isSmoothTest_near μ g' hε) hcon g)
  obtain ⟨U, hU, hinv⟩ := hf.exists_finOne_mul
  refine ⟨U, hU, fun hbot => hfv ?_⟩
  have hmem : σ.integrated μ (UnitaryRep.ccToL1 μ f) v ∈
      fixedSubspace σ (openSubgroupOf U hU : Subgroup (AdelicGLn.FiniteAdelicGL K n)) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Subgroup.coe_subtype, finProj_eq_finOne]
    refine map_integrated_of_left_invariant (fun x => ?_) v
    rw [← map_inv]
    exact hinv u⁻¹ (U.inv_mem hu) x
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℂ).1 hmem
end GroundTheory.Automorphic.MultiplicityOne
