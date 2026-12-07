-- Prove2me | solution 2 for GlobalTheory.SliceFinDim.slice_pureA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:36:51.399536+00:00
-- url     : https://prove2.me/submissions/1eef0c47-f823-4e3d-97c0-8a84ef46bcba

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
