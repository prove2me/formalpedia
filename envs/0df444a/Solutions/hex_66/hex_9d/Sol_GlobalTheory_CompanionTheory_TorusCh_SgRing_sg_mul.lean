-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.SgRing.sg_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:07.657553+00:00
-- url     : https://prove2.me/submissions/67850625-3568-4547-9769-727db66cf56e

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvolutionAdjoinNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
  GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.SgRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem solution (d : GL (Fin n) E) (X Y : Matrix (Fin n) (Fin n) E) : sg d (X * Y) = sg d Y * sg d X := by
  simp only [sg, Matrix.map_mul, Matrix.transpose_mul, mul_assoc,
    Units.inv_mul_cancel_left]

#print axioms solution
