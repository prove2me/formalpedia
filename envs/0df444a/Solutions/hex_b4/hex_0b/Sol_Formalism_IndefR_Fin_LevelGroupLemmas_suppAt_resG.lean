-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.suppAt_resG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:16.346779+00:00
-- url     : https://prove2.me/submissions/f28c6ca7-4447-43be-9cfc-964b83e0232f

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_b3.hex_3f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG
import Theorems.hex_e6.hex_c4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_algIdem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) {ε ε' : AF D.host.F}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (hε : IsIdempotentElem ε) (g : GA D V) {e : AE D}
    (he : e + cA D e = algebraMap (AF D.host.F) (AE D) ε) : SuppAt e V (resG V ε g) := by
  intro i j
  rw [he, mt_resG V hε, resM, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, algIdem hε]
end Formalism.IndefR.Fin.LevelGroupLemmas
