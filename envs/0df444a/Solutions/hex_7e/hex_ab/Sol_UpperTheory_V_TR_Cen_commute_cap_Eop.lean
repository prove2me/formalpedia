-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.commute_cap_Eop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:27.220572+00:00
-- url     : https://prove2.me/submissions/5b5d1043-b8b8-4c78-8c7f-54e8c889357f

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_ca.hex_83.Thm_UpperTheory_V_TR_Cen_commute_cap_of_commute_Eop
import Theorems.hex_1e.hex_95.Thm_GlobalTheory_CuspRep_Eop_comm
import Theorems.hex_d8.hex_c5.Thm_GlobalTheory_CuspRep_cap_comm
import Theorems.hex_a4.hex_e6.Thm_UpperTheory_V_TR_Eop_comm
import Theorems.hex_56.hex_40.Thm_UpperTheory_V_TR_cap_comm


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
theorem _root_.solution (τ τ' : InfinitePlace E) (u : ℂ) (i j : Fin a) : Commute (cap τ u) (Eop τ' i j) := by
  by_cases h : τ = τ'
  · subst h; exact cap_comm τ u i j
  · exact commute_cap_of_commute_Eop τ u _ fun k l => Eop_comm h k l i j
end UpperTheory.V.TR.Cen
