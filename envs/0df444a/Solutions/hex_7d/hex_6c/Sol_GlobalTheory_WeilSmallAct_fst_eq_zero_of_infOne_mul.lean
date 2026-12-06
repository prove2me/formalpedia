-- Prove2me | solution 1 for GlobalTheory.WeilSmallAct.fst_eq_zero_of_infOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:15:58.925343+00:00
-- url     : https://prove2.me/submissions/e0c54b83-1207-49c3-b924-54942dd3915b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct

theorem solution {F : Type} [Field F] [NumberField F] (a : AF F) (h : infOne F * a = 0) : a.1 = 0 := by
  have h1 := congr_arg Prod.fst h
  have h2 : (1 : Ainf F) * a.1 = 0 := h1
  simpa using h2
