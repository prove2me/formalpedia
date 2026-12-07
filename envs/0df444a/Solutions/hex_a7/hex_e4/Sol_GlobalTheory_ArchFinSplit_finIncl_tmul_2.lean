-- Prove2me | solution 2 for GlobalTheory.ArchFinSplit.finIncl_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:02:19.392947+00:00
-- url     : https://prove2.me/submissions/0d32d599-9ff9-4d50-94f7-601de0a45656

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchFinSplit
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (x : E) (a : FiniteAdeleRing (𝓞 F) F) :
    finIncl F E (x ⊗ₜ[F] a) = ((0, a) : AdeleRing (𝓞 F) F) ⊗ₜ[F] x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
