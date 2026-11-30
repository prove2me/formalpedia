-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.fzHol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:40:42.802622+00:00
-- url     : https://prove2.me/submissions/6c4cf610-1f4d-4774-8535-9269acb27497

import Mathlib
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_AnalyticAtDet
import Definitions.hex_70.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulConjTransposeEq
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Theorems.hex_99.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_det_comp
import Theorems.hex_76.hex_11.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_first_cayley_block
import Theorems.hex_b1.hex_9e.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_inverse_first_block
import Theorems.hex_f2.hex_74.Thm_PositivityTheory_Rg_Sw_HSt_isOpen_domZ
import Theorems.hex_e6.hex_a6.Thm_PositivityTheory_Rg_Sw_HSt_gset_sub_domZ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : FzHol := by
  intro n m e
  refine ⟨isOpen_domZ, gset_sub_domZ, ?_⟩
  rintro ⟨z, x⟩ ⟨-, hx⟩
  have hx' : (IsUnit (det x) ∧ (u1 x).det ≠ 0 ∧ (u2 x).det ≠ 0 ∧ (ub1 x).det ≠ 0) ∧
      (u1 x).det * (ub1 x).det ∈ Complex.slitPlane := hx
  have hdet : x.det ≠ 0 := hx'.1.1.ne_zero
  have hsn : AnalyticAt ℂ (Prod.snd : ℂ × M2 n → M2 n) (z, x) := analyticAt_snd
  have hu1' := AnalyticAt.comp (g := fun y : M2 n => u1 y) (analyticAt_first_cayley_block x) hsn
  have hub1' := AnalyticAt.comp (g := fun y : M2 n => ub1 y) (analyticAt_inverse_first_block x hdet) hsn
  have hu1 : AnalyticAt ℂ (fun q : ℂ × M2 n => u1 q.2) (z, x) := hu1'
  have hub1 : AnalyticAt ℂ (fun q : ℂ × M2 n => ub1 q.2) (z, x) := hub1'
  have hD : AnalyticAt ℂ (fun q : ℂ × M2 n => q.2.det) (z, x) :=
    analyticAt_det_comp (F := fun q : ℂ × M2 n => q.2) hsn
  have hU : AnalyticAt ℂ (fun q : ℂ × M2 n => (u1 q.2).det) (z, x) := analyticAt_det_comp hu1
  have hUb : AnalyticAt ℂ (fun q : ℂ × M2 n => (ub1 q.2).det) (z, x) := analyticAt_det_comp hub1
  have h1 : AnalyticAt ℂ (fun q : ℂ × M2 n => q.2.det ^ e) (z, x) := hD.zpow hdet
  have h2 : AnalyticAt ℂ (fun q : ℂ × M2 n => (u1 q.2).det ^ (-(m : ℤ))) (z, x) :=
    hU.zpow hx'.1.2.1
  have h3 : AnalyticAt ℂ
      (fun q : ℂ × M2 n => ((u1 q.2).det * (ub1 q.2).det) ^ (-q.1)) (z, x) :=
    (hU.mul hUb).cpow analyticAt_fst.neg hx'.2
  exact (h1.mul h2).mul h3
end PositivityTheory.Rg.Sw.HSt
