-- Prove2me | solution 1 for Formalism.L2.Col.torsionLevelElement_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:12.922327+00:00
-- url     : https://prove2.me/submissions/b12cff3c-36de-484d-87c3-1db3ebe76e0a

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (n : ℕ) (SG V : Finset (HeightOneSpectrum (𝓞 X.E))) (r : ℕ) (ζ : NumberField.Units.torsion X.E) (w : SG) :
    Units.val (v0kG n SG V r ζ w) =
      Matrix.diagonal fun i : Fin n => if w.1 ∈ V ∧ i.val < r then 1 else Ideal.Quotient.mk w.1.asIdeal ((ζ : (𝓞 X.E)ˣ) : 𝓞 X.E) := by
  ext i j
  rw [torsionLevelElement_apply, Matrix.diagonal_apply]
end Formalism.L2.Col
