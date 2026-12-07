-- Prove2me | solution 2 for GlobalTheory.CNorm.mem_fix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:57.951476+00:00
-- url     : https://prove2.me/submissions/391b8979-01cb-49ef-8a57-ef14abcf3047

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CNorm
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
theorem solution {A : Type} [CommGroup A] (σ : A →* A) (a : A) :
    a ∈ _root_.GlobalTheory.CNorm.fix σ ↔ σ a = a := by 
  exact Iff.rfl
