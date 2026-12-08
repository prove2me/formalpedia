-- Prove2me | solution 3 for GlobalTheory.ArchDecay.archOut_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:21:43.12616+00:00
-- url     : https://prove2.me/submissions/58dc0fab-73a1-494e-9580-c4dd572fc76c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch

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
theorem solution (x : κ → AF F) : archOut F κ x = (ubasis F κ).equivFun (arch F x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold archOut; try unfold ubasis; try unfold equivFun; first | rfl | simp_all | ring | omega | grind | aesop)
