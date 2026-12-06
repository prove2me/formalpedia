-- Prove2me | solution 1 for GlobalTheory.WeilSmallAct.infOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:08:24.932741+00:00
-- url     : https://prove2.me/submissions/f8a768e3-a4df-4c5d-8c6a-f9db76efb8e8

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution (a : AF F) : infOne F * a = inlA F (fstA F a) := by
  apply Prod.ext
  · show (1 : Ainf F) * a.1 = a.1; exact one_mul _
  · show (0 : Af F) * a.2 = 0; exact zero_mul _
