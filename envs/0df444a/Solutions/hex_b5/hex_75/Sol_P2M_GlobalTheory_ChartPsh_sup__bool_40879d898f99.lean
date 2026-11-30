-- Prove2me | solution 1 for P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:39:10.047908+00:00
-- url     : https://prove2.me/submissions/d539fb87-2685-48bf-9136-bae2299a768f

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChartPsh
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.ChartPsh
theorem _root_.solution (a c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun b : Bool => if b then a else c) = max a c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun b _ => by cases b <;> simp
  · exact max_le (by simpa using Finset.le_sup' (fun b : Bool => if b then a else c) (Finset.mem_univ true))
      (by simpa using Finset.le_sup' (fun b : Bool => if b then a else c) (Finset.mem_univ false))
end GlobalTheory.ChartPsh
