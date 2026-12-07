-- Prove2me | solution 2 for GlobalTheory.SymplSkew.cAF_incAF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:49:11.524572+00:00
-- url     : https://prove2.me/submissions/d76d18f6-4d2d-4110-acfc-48c30cd49426

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticTraceFormAlternatingSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory GlobalTheory.SymplSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (e : E) : cAF σ (incAF F E e) = incAF F E (σ e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
