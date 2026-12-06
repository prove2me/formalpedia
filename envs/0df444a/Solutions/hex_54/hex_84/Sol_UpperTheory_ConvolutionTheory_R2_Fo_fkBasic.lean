-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Fo.fkBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:39.435534+00:00
-- url     : https://prove2.me/submissions/9c3a5ae8-4d4d-4ebf-93c9-9411a22f08c4

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_e0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkBasic
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.Fo
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (O : Ops F), (∀ N N' : Submodule ℂ (S4 F), N ≤ N' → ∀ m m', m ≤ m' → O.Fk N m ≤ O.Fk N' m') ∧
    (∀ N m w i, ∀ φ ∈ O.Fk N m, O.x w i φ ∈ O.Fk N (m + 1)) ∧
    ∀ N : Submodule ℂ (S4 F), FiniteDimensional ℂ N → ∀ m, FiniteDimensional ℂ (O.Fk N m) := by
  intro F _ _ _ O
  have hs : ∀ (N : Submodule ℂ (S4 F)) (m : ℕ),
      O.Fk N (m + 1) = O.Fk N m ⊔ ⨆ w, ⨆ i, (O.Fk N m).map (O.x w i) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro N N' h m m' hm
    have h1 : ∀ k, O.Fk N k ≤ O.Fk N' k := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [hs, hs]
        exact sup_le_sup ih (iSup_mono fun w => iSup_mono fun i => Submodule.map_mono ih)
    have h2 : Monotone (O.Fk N') := monotone_nat_of_le_succ fun k => by
      rw [hs]; exact le_sup_left
    exact (h1 m).trans (h2 hm)
  · intro N m w i φ hφ
    rw [hs]
    refine Submodule.mem_sup_right ?_
    refine Submodule.mem_iSup_of_mem w ?_
    refine Submodule.mem_iSup_of_mem i ?_
    exact Submodule.mem_map_of_mem hφ
  · intro N hN m
    induction m with
    | zero => exact hN
    | succ k ih =>
      rw [hs]
      haveI := ih
      haveI : ∀ w : InfinitePlace F, FiniteDimensional ℂ
          (⨆ i, (O.Fk N k).map (O.x w i) : Submodule ℂ (S4 F)) := fun w =>
        Submodule.finiteDimensional_iSup _
      haveI : FiniteDimensional ℂ
          (⨆ w, ⨆ i, (O.Fk N k).map (O.x w i) : Submodule ℂ (S4 F)) :=
        Submodule.finiteDimensional_iSup _
      exact Submodule.finiteDimensional_sup _ _
end UpperTheory.ConvolutionTheory.R2.Fo
