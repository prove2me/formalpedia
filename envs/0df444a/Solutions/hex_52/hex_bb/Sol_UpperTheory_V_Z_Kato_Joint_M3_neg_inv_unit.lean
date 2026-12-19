-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Joint.M3.neg_inv_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T17:41:08.722424+00:00
-- url     : https://prove2.me/submissions/179126ee-e15f-4ccf-bede-ca8e9f302281

import Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
import Definitions.hex_f1.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ExistsFiniteExtEisensteinUnitFunctionalMem
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_inv_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.EisM
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint UpperTheory.V.Z.Kato.Joint.M3
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.Z.Kato.Joint.M3
theorem _root_.solution {N : ℕ} {y : ZMod N} (h : IsUnit y) : (-y)⁻¹ = -y⁻¹ := by
  obtain ⟨u, rfl⟩ := h
  rw [← Units.val_neg, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_neg, Units.val_neg]
end UpperTheory.V.Z.Kato.Joint.M3
