-- Prove2me | solution 2 for GlobalTheory.NormLevelCompare.signature_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:34:09.580011+00:00
-- url     : https://prove2.me/submissions/3baf3970-5c94-4bf3-aec1-129e71d3a662

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
  [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
omit [Algebra K E] [IsCMField E] [IsScalarTower ℚ E W] [Module (𝓞 E) W]
  [IsScalarTower (𝓞 E) E W]
theorem solution (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (p q : ℕ) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasSignature E h p q ↔ ∀ τ, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasSignatureAt h τ p q := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasSignature; try unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasSignatureAt; first | tauto | simp_all | grind | aesop)
