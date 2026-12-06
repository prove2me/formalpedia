-- Prove2me | solution 1 for GlobalTheory.BranchFormula.integrality
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:58.847682+00:00
-- url     : https://prove2.me/submissions/91b9eb3b-99b6-451b-838a-aa371cd0b058

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe
import Theorems.hex_ae.hex_75.Thm_GlobalTheory_BranchBasis_isBasisAt_block
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_BranchFormula_brAt_eq_pullback
import Theorems.hex_af.hex_83.Thm_GlobalTheory_BranchFormula_brStd_mem_delStd
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_BranchFormula_isBlock_embGL
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_BranchFormula_isBlock_mul_lastGL
import Theorems.hex_2b.hex_bc.Thm_GlobalTheory_BranchFormula_onePlace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem solution (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : Integrality := by
  intro K _ _ ι _ N n hN lam sg hI hS M t ht G hG
  simp only [delK, delP, transLat, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.coe_restrictScalars,
    Submodule.subtype_apply] at hG ⊢
  intro w B hB
  have hb : ∀ τ, IsBlock hN ((embGL K n N hN.symm (B τ) * lastGL K N (Units.mk0 (t τ) (ht τ)) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) (B τ : Matrix (Fin n) (Fin n) K) (t τ) :=
    fun τ => isBlock_mul_lastGL (isBlock_embGL K hN (B τ)) (Units.mk0 (t τ) (ht τ))
  obtain ⟨s, hs, h1⟩ := hG w _ fun τ => GlobalTheory.BranchBasis.isBasisAt_block K N n hN w (M τ) (t τ) (B τ) _ (hb τ) (hB τ)
  refine ⟨s, hs, ?_⟩
  rw [← rhoK_coe] at h1 ⊢
  rw [← brAt_eq_pullback hN hI hS B _ t ht hb G]
  have h2 := brStd_mem_delStd (onePlace h6) hN hI hS (s • _) h1
  rw [LinearMap.map_smul_of_tower] at h2
  exact h2
