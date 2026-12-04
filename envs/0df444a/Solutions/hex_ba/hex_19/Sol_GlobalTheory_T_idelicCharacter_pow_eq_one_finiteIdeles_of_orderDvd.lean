-- Prove2me | solution 1 for GlobalTheory.T.idelicCharacter_pow_eq_one_finiteIdeles_of_orderDvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:56:30.717685+00:00
-- url     : https://prove2.me/submissions/f67c0a4c-bb75-4f83-b581-e489ab218f97

import Mathlib
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvd
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvdStatement
import Theorems.hex_08.hex_39.Thm_GlobalTheory_CharOrderFin_char_pow_eq_one_of_orderDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (c : (AE D)ˣ →* Circle) (χ : HChar D.host.E), ChrEq c χ → ∀ n : ℕ, χ.OrderDvd n → ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → c x ^ n = 1 := by
  first | exact @GlobalTheory.CharOrderFin.char_pow_eq_one_of_orderDvd | (intros; apply GlobalTheory.CharOrderFin.char_pow_eq_one_of_orderDvd <;> all_goals assumption)
