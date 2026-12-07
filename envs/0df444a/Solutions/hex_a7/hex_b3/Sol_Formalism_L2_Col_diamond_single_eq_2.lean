-- Prove2me | solution 2 for Formalism.L2.Col.diamond_single_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:23:46.862792+00:00
-- url     : https://prove2.me/submissions/980caeef-8c97-45af-b230-e130fd722407

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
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
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
open Classical
theorem solution (P : ST) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) : diamondOperatorOnForms' C Λ P c = diaG C Λ (Pi.mulSingle P c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
