-- Prove2me | solution 1 for GlobalTheory.RootEx.VolN.isMulRightInvariant_volN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T20:34:13.824845+00:00
-- url     : https://prove2.me/submissions/c60e77ef-a3ba-4e0c-b47d-af0701db3ea3

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_RootEx_VolN_mkNel_mul
import Theorems.hex_72.hex_e7.Thm_GlobalTheory_RootEx_VolN_det_rm_N
import Theorems.hex_92.hex_40.Thm_GlobalTheory_RootEx_VolN_map_volN_of_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.VolN
open GlobalTheory.RootEx.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
namespace GlobalTheory.RootEx.VolN
theorem _root_.solution (p : ℕ) : (volN ν n c p).IsMulRightInvariant :=
  ⟨fun g => map_volN_of_affine ν p _ _ (det_rm_N p g) _ (mkNel_mul p g)⟩
end GlobalTheory.RootEx.VolN
