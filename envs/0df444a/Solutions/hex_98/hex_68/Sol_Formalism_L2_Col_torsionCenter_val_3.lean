-- Prove2me | solution 3 for Formalism.L2.Col.torsionCenter_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:52:18.88115+00:00
-- url     : https://prove2.me/submissions/b404b324-26d7-4074-aec0-91341638bf77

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
theorem solution (V : Finset (HeightOneSpectrum (𝓞 X.E))) (r : ℕ) (ζ : NumberField.Units.torsion X.E) (w : V) :
    Units.val (v0Z V r ζ w) = Matrix.diagonal fun _ => Ideal.Quotient.mk w.1.asIdeal ((ζ : (𝓞 X.E)ˣ) : 𝓞 X.E) := by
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
  | (try unfold X.E; first | rfl | simp_all | ring | omega | grind | aesop)
