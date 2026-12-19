-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.quotMk_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:43:02.239109+00:00
-- url     : https://prove2.me/submissions/a5c63c58-49d1-4249-9025-d6d90769a661

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_17.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_QuotMk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_44.hex_38.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_centralSection
import Theorems.hex_ef.hex_e4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_coe_mul
import Theorems.hex_4d.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_82.hex_b6.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_mul_of_mem
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_03.hex_3f.Thm_UpperTheory_V_KernelIndexFullLattice_splitEq_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.QuotMk := by
  intro E _ _ _ a g
  have h0 : mk (latticeGL E a) (Quotient.out (mk (latticeGL E a) g)) = mk (latticeGL E a) g :=
    Quotient.out_eq _
  obtain ⟨⟨l, hl⟩, e⟩ := mk_eq_iff.1 h0.symm
  obtain ⟨γ, n, rfl⟩ := mem_latticeGL_iff.1 hl
  have hγ1 : AdelicGLn.diagonal E a γ ∈ Reduction.normOneGL E a := Reduction.rationalGL_le_normOneGL ⟨γ, rfl⟩
  have hγΓ : (⟨AdelicGLn.diagonal E a γ, hγ1⟩ : Reduction.normOneGL E a) ∈ UpperTheory.V.KernelIndexFullLattice.Γ1 E a := ⟨γ, rfl⟩
  have h1 : retractOne (ratGL E a γ * splitCentre E a 1 ^ n * g) =
      (⟨AdelicGLn.diagonal E a γ, hγ1⟩ : Reduction.normOneGL E a) * retractOne g := by
    have h2 := retractOne_coe_mul (⟨AdelicGLn.diagonal E a γ, hγ1⟩ : Reduction.normOneGL E a)
      (splitCentre E a 1 ^ n * g)
    have h3 : retractOne (K := E) (n := a) (splitCentre E a 1 ^ n * g) = retractOne g := by
      rw [← splitCentre_intCast, UpperTheory.V.KernelIndexFullLattice.splitEq_holds, retractOne_mul, retractOne_centralSection, one_mul]
    rw [h3] at h2
    rw [mul_assoc]
    exact h2
  unfold UpperTheory.V.KernelIndexFullLattice.quotMap
  rw [← e]
  exact (congrArg _ h1).trans (RightCosetSpace.mk_mul_of_mem hγΓ _)
end UpperTheory.V.KernelIndexFullLattice
