-- Prove2me | solution 2 for GlobalTheory.Prism.unitMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:23.419055+00:00
-- url     : https://prove2.me/submissions/6769dd6e-fb32-4a6d-b5ac-6641f38898d1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
theorem solution {K : FinExt l} (P : Obj l ↥(OL K)) (e : P.A ≃+* Ainf l) (a : P.A) :
    unitMap P e a = inclW l (e a) ⊗ₜ[ℤ_[l]] (1 : ℤ_[l]) := by 
  rfl
