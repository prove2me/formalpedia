-- Prove2me | solution 2 for Formalism.L2.Col.formGSD_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:12.311593+00:00
-- url     : https://prove2.me/submissions/47b29d52-72f4-477b-8ce7-cb147c23f546

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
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
theorem solution (a : (formGSD C Λ).G) (d : (formGSD C Λ).D) :
    a • d = ((FormG.incl Λ a : UF X.E n × GLG X.E n SG) • (d : DecoSet X.E n ST SG) : DecoSet X.E n ST SG) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
