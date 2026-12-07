-- Prove2me | solution 2 for Formalism.L2.Col.Deco.isDnA_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:13:07.394092+00:00
-- url     : https://prove2.me/submissions/693cbc3a-3c4e-41ee-baf6-b8a27043e769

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
