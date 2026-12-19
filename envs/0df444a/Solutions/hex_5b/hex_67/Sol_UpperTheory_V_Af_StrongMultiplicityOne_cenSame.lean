-- Prove2me | solution 1 for UpperTheory.V.Af.StrongMultiplicityOne.cenSame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:46:39.310541+00:00
-- url     : https://prove2.me/submissions/1ba4d5e4-7876-4443-95cb-9545d9416212

import Mathlib
import Definitions.hex_01.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_StrongMultOneC
import Definitions.hex_28.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_CenSame
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V.Af.Smo hiding psiR conv Cen SameSat ArchStep LinChange ArchKir PsiInf EmbY FinKir ChartCont ConvCont ConvFub ConvNice SeedConv EigMap KillP SphAll Vanish OrthStep OrthConv EigOfSat Seed SetUp Pair CenSame
open GlobalTheory.CuspRep (Cinf Lie chart infGL pInf sInf toL lmul invSet)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory.V UpperTheory.V.Af.StrongMultiplicityOne
namespace UpperTheory.V.Af.StrongMultiplicityOne
theorem _root_.solution :
    UpperTheory.V.Af.Smo.CentEq → UpperTheory.V.Af.StrongMultiplicityOne.SetUp → UpperTheory.V.Af.StrongMultiplicityOne.CenSame := by
  intro hC hS E _ _ n U U' hU hs hc φ' hφ' s g'
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨S, B, hB, hk, hk'⟩ := hS E n U U' hs φ φ'
  have loc : ∀ w ∉ S, ∀ k ∈ GlobalTheory.LFun.KGL w n, InKS S (locGL E n w k) := by
    intro w hw k hkk
    refine ⟨fun x hx => GlobalTheory.CuspRep.pLoc_locGL_of_ne (show x ≠ w from fun e => hw (e ▸ hx)) _, fun x => ?_⟩
    by_cases e : x = w
    · subst e
      rw [GlobalTheory.CuspRep.pLoc_locGL]
      exact hkk
    · rw [GlobalTheory.CuspRep.pLoc_locGL_of_ne e]
      exact one_mem _
  have e := hC E n S B φ.1 φ'.1 φ.2.1.continuous φ'.2.1.continuous φ.2.1.isLeftInvariant φ'.2.1.isLeftInvariant
    (fun w hw => ⟨(hB w hw).2.1 φ hφ fun g k h => hk g _ (loc w hw k h),
      (hB w hw).2.2 φ' hφ' fun g k h => hk' g _ (loc w hw k h)⟩) hk hk'
  obtain ⟨g, hg⟩ : ∃ g, φ.1 g ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Subtype.ext (funext h))
  obtain ⟨z, hz⟩ : ∃ z : (Ad E)ˣ, Reduction.centralSection E n s = GeneralLinearGroup.scalar (Fin n) z :=
    ⟨_, Units.ext rfl⟩
  have e1 := e z g g'
  rw [← hz, apply_mul_centralSection_of_mem (hc hφ)] at e1
  rw [Reduction.centralSection_mul_comm]
  exact (mul_left_cancel₀ hg e1).symm
end UpperTheory.V.Af.StrongMultiplicityOne
