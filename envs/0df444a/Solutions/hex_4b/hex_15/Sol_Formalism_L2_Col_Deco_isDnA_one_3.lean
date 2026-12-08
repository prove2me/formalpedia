-- Prove2me | solution 3 for Formalism.L2.Col.Deco.isDnA_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:13.082481+00:00
-- url     : https://prove2.me/submissions/d4ca798e-8484-4acd-8bdd-8aa209fdc711

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution (P : ST) (q : 𝓞 E) (d d' : Deco E n ST SG) :
    Deco.IsDnA P q 1 d d' ↔ Deco.IsDn P q d d' := by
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
  | (try unfold Deco.IsDnA; try unfold Deco.IsDn; first | rfl | simp_all | ring | omega | grind | aesop)
