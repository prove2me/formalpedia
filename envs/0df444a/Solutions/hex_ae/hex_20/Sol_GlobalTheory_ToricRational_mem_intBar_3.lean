-- Prove2me | solution 3 for GlobalTheory.ToricRational.mem_intBar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:19.274876+00:00
-- url     : https://prove2.me/submissions/1b50684b-aea6-497d-ba75-f4bbc49a6132

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
variable {O}
theorem solution {x : AlgebraicClosure (FractionRing O)} : x ∈ intBar O ↔ IsIntegral O x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold intBar; try unfold IsIntegral; first | tauto | simp_all | grind | aesop)
