-- Prove2me | solution 3 for GlobalTheory.AdeleCharProd.ofInt_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:56:37.78862+00:00
-- url     : https://prove2.me/submissions/51f43e80-470d-4017-8f44-1e9b01ae79ab

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
theorem solution (p q : ∀ v : HeightOneSpectrum (𝓞 F), HeightOneSpectrum.adicCompletionIntegers F v) :
    ofInt (p + q) = ofInt p + ofInt q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofInt; first | rfl | ring | abel | norm_num | simp_all | grind)
