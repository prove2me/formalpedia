-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.inv_val_torusElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:22.702043+00:00
-- url     : https://prove2.me/submissions/e15782e1-c8f8-44ba-be3b-ac68f6d53bac

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
theorem _root_.solution (ϖ : kˣ) (a : Fin n → ℤ) :
    ((GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a)⁻¹).val = diagonal fun i => ((ϖ : k) ^ a i)⁻¹ := by
  set t := GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a
  have h1 : t.val * diagonal (fun i => ((ϖ : k) ^ a i)⁻¹) = 1 := by
    rw [GlobalTheory.GLDoubling.val_torusElt, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero ϖ))
  calc (t⁻¹).val = (t⁻¹).val * (t.val * diagonal (fun i => ((ϖ : k) ^ a i)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
end PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
