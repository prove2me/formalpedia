-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.GR.mem_ltOneIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:04.538063+00:00
-- url     : https://prove2.me/submissions/492ffb1b-f453-4350-8e61-f7e992015441

import Mathlib
import Definitions.hex_0d.hex_e7.Def_ReciprocityTheory_DualLattices_SumInvMulTrace
import Definitions.hex_5b.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardLe
import Definitions.hex_4f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
theorem solution {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) (r : R) :
    r ∈ ltOneIdeal v R hv ↔ v (algebraMap R C r) < 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ltOneIdeal; try unfold algebraMap; first | tauto | simp_all | grind | aesop)
