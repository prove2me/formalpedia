-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Fo.fkD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:27.273046+00:00
-- url     : https://prove2.me/submissions/23489873-67aa-4a1d-863b-e50823299a59

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_e0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkBasic
import Definitions.hex_f6.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CwShift
import Definitions.hex_61.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_VacAnn
import Definitions.hex_9a.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkD
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_54.hex_84.Thm_UpperTheory_ConvolutionTheory_R2_Fo_fkBasic
import Theorems.hex_7e.hex_18.Thm_UpperTheory_ConvolutionTheory_R2_Fo_vacAnn
import Theorems.hex_a4.hex_3e.Thm_UpperTheory_ConvolutionTheory_R2_Fo_weyl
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
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (δ : F) (O : Ops F) (N : Submodule ℂ (S4 F)), N ≤ Vac δ → ∀ m w i, ∀ φ ∈ O.Fk N m, O.d w i φ ∈ O.Fk N (m + 1) := by
  intro F _ _ _ δ O N hN m
  obtain ⟨hmono, hx, -⟩ := UpperTheory.ConvolutionTheory.R2.Fo.fkBasic F O
  induction m with
  | zero =>
    intro w i φ hφ
    have hφ' : φ ∈ N := hφ
    rw [UpperTheory.ConvolutionTheory.R2.Fo.vacAnn F δ O φ (hN hφ') w i]
    exact Submodule.smul_mem _ _ (hx N 0 w i φ hφ)
  | succ m ih =>
    intro w i
    have hle : O.Fk N (m + 1) ≤ (O.Fk N (m + 1 + 1)).comap (O.d w i) := by
      change O.Fk N m ⊔ ⨆ w', ⨆ j, (O.Fk N m).map (O.x w' j) ≤ _
      refine sup_le ?_ (iSup_le fun w' => iSup_le fun j => ?_)
      · intro ψ hψ
        exact hmono N N le_rfl (m + 1) (m + 1 + 1) (Nat.le_succ _) (ih w i ψ hψ)
      · rw [Submodule.map_le_iff_le_comap]
        intro ψ hψ
        change O.d w i (O.x w' j ψ) ∈ O.Fk N (m + 1 + 1)
        have hc := congrArg (fun T : Module.End ℂ (S4 F) => T ψ) (UpperTheory.ConvolutionTheory.R2.Fo.weyl F O w w' i j).2
        have hc' : O.d w i (O.x w' j ψ) = O.x w' j (O.d w i ψ) + (if w = w' ∧ i = j then (1 : Module.End ℂ (S4 F)) else 0) ψ := hc
        rw [hc']
        refine Submodule.add_mem _ (hx N (m + 1) w' j _ (ih w i ψ hψ)) ?_
        split_ifs
        · exact hmono N N le_rfl m (m + 1 + 1) (by omega) hψ
        · exact Submodule.zero_mem _
    exact fun φ hφ => hle hφ
end UpperTheory.ConvolutionTheory.R2.Fo
