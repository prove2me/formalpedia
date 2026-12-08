-- Prove2me | solution 3 for GlobalTheory.SliceFinDim.slice_pureA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:16:03.561963+00:00
-- url     : https://prove2.me/submissions/fd05daf9-63c7-4296-a9af-1ac4a352c30c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (y : κ → Ainf F) (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ → Af F) → ℂ) :
    slice F y (pureA F f g) = f (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (y i)) • g := by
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
  | (try unfold slice; try unfold pureA; try unfold InfiniteAdeleRing.ringEquiv_mixedSpace; first | rfl | ring | abel | norm_num | simp_all | grind)
