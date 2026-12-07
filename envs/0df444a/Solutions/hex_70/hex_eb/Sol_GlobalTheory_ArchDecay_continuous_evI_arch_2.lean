-- Prove2me | solution 2 for GlobalTheory.ArchDecay.continuous_evI_arch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:01:13.673798+00:00
-- url     : https://prove2.me/submissions/b111755d-71d3-41db-8493-0905d72a4073

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Theorems.hex_45.hex_61.Thm_GlobalTheory_IdeleDecay_continuous_evI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay
variable (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]
theorem _root_.solution : Continuous (evI F) := by
  first
  | exact GlobalTheory.IdeleDecay.continuous_evI
  | (intros; exact GlobalTheory.IdeleDecay.continuous_evI)
  | (apply GlobalTheory.IdeleDecay.continuous_evI <;> first | assumption | infer_instance)
