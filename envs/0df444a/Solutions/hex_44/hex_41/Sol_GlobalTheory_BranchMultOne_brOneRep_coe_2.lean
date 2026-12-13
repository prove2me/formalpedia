-- Prove2me | solution 2 for GlobalTheory.BranchMultOne.brOneRep_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:42:01.126501+00:00
-- url     : https://prove2.me/submissions/bd25547d-5a9e-49d6-8491-4efa62678f02

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BranchMultOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N n : ℕ}
theorem solution (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) (hI : Formalism.L2.Col.Br.Interlace hN lam sg)
    (hS : Formalism.L2.Col.Br.SameShift lam sg) (f : nablaSq ℂ N lam) :
    (((brOneRep hN lam sg hI hS).toLinearMap f : nablaSq ℂ n sg) : MvPolynomial (Fin n × Fin n) ℂ) =
      GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne ℂ hN lam sg f := by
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
  | (try unfold MvPolynomial; try unfold GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne; try unfold lam; first | rfl | simp_all | ring | omega | grind | aesop)
