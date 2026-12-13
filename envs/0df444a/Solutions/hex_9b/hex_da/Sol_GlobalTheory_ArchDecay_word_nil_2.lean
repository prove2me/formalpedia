-- Prove2me | solution 2 for GlobalTheory.ArchDecay.word_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T14:30:00.783753+00:00
-- url     : https://prove2.me/submissions/c95eecc4-63ac-4bc0-9318-bb336de59ec1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_ShuffleAlgebra_word_nil
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SmVec.word_nil


set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (f : (κ → AF F) → ℂ) : word F [] f = f := by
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
  | (try unfold word; first | rfl | simp_all | ring | omega | grind | aesop)
