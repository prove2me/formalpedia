-- Prove2me | solution 1 for GlobalTheory.AnPer.CloseTaylor.eventually_shift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:39:25.438795+00:00
-- url     : https://prove2.me/submissions/1152cdbd-a998-4817-b3b8-de70e9bbc6ab

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHolomorphicExtOfValues
import Definitions.hex_8f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorAddSquareZeroNilpotentStatement
import Definitions.hex_21.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceTaylorAlgHomStatement
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyShiftMem
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d0.hex_d7.Thm_GlobalTheory_constantCoeff_taylorPts
import Theorems.hex_1a.hex_10.Thm_GlobalTheory_curryPts_apply
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_99.hex_80.Thm_GlobalTheory_taylorPts_const
import Theorems.hex_ea.hex_cc.Thm_GlobalTheory_taylorPts_coord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.constantCoeff_taylorPts
attribute [local simp] GlobalTheory.curryPts_apply
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.taylorPts_const
attribute [local simp] GlobalTheory.taylorPts_coord



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter Topology TopologicalSpace CategoryTheory GlobalTheory.AnPer GlobalTheory.CatCoh GlobalTheory.Cris TensorProduct
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.CloseTaylor
variable {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}
omit [DecidableEq I]
namespace GlobalTheory.AnPer.CloseTaylor
theorem _root_.solution {W : Opens (Tot I g)} {w : Fin g → ℂ} (hw : ((0 : I → ℂ), w) ∈ W) :
    ∀ᶠ x : I ⊕ Fin g → ℂ in 𝓝 0, (0, w) + splitL I g x ∈ W := by
  have hc : Continuous (fun x : I ⊕ Fin g → ℂ ↦ ((0, w) : Tot I g) + splitL I g x) :=
    continuous_const.add (splitL I g).continuous
  refine hc.continuousAt.eventually (W.isOpen.mem_nhds ?_)
  simpa using hw
end GlobalTheory.AnPer.CloseTaylor
