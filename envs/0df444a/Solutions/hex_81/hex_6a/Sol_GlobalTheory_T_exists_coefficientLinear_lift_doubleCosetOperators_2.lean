-- Prove2me | solution 2 for GlobalTheory.T.exists_coefficientLinear_lift_doubleCosetOperators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:26.978709+00:00
-- url     : https://prove2.me/submissions/95b8e40b-6725-42b6-9be5-35f58e082741

import Mathlib
import Definitions.hex_de.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientLinearLiftDoubleCosetOperators
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_7f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientLinearLiftDoubleCosetOperatorsStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1c.hex_29.Thm_GlobalTheory_HeckeLiftN_heckeLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (C : NChoice D) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E), HeckeStdPlain → GenHyp M C.Q → MtInput D M tup C.Q → HeckeLift0 (mt0 M) C.Q := by
  first | exact @GlobalTheory.HeckeLiftN.heckeLift | exact GlobalTheory.HeckeLiftN.heckeLift | (intros; apply GlobalTheory.HeckeLiftN.heckeLift <;> assumption)
end _root_.GlobalTheory.T
