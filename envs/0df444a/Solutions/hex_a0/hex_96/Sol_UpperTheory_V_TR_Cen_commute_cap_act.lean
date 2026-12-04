-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.commute_cap_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:56:30.346936+00:00
-- url     : https://prove2.me/submissions/07bd0bc1-0baf-4a15-b73b-a14ace693e25

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_1b.hex_32.Thm_UpperTheory_V_TR_Cen_commute_cap_lie
import Theorems.hex_3d.hex_60.Thm_UpperTheory_V_TR_Cen_commute_cap_finRep
import Theorems.hex_e4.hex_35.Thm_UpperTheory_V_TR_Cen_commute_cap_rt_infGL
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.TR.Cen
theorem _root_.solution (τ : InfinitePlace E) (u : ℂ) (o : Op E a) : Commute (cap (a := a) τ u) (act o) := by
  cases o with
  | fin k => exact commute_cap_finRep τ u k
  | cpt k => exact commute_cap_rt_infGL τ u _
  | lie X => exact commute_cap_lie τ u X
end UpperTheory.V.TR.Cen
