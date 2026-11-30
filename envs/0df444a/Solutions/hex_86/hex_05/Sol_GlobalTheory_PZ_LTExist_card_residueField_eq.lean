-- Prove2me | solution 1 for GlobalTheory.PZ.LTExist.card_residueField_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:11:37.335171+00:00
-- url     : https://prove2.me/submissions/71f16531-9a35-4d23-9c3e-f02bba370a63

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_PZ_LTExist_finrank_inf_maximalUnramifiedExtension
import Theorems.hex_d9.hex_9a.Thm_GlobalTheory_PZ_LTExist_kur_eq
import Theorems.hex_32.hex_35.Thm_GroundTheory_LocalField_card_residueField_eq_pow_residueDegree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] om_isValuativeTopology
attribute [local instance] om_valuativeExtension
variable {l}
attribute [local instance] finExt_finiteDimensional
namespace GlobalTheory.PZ.LTExist
theorem _root_.solution (K : FinExt l) : Nat.card 𝓀[↥K.1] = resCard K := by
  rw [card_residueField_eq_pow_residueDegree ℚ_[l] ↥K.1, GroundTheory.LocalField.Padic.card_residueField,
    ← finrank_inf_maximalUnramifiedExtension K.1, ← kur_eq]
  rfl
end GlobalTheory.PZ.LTExist
