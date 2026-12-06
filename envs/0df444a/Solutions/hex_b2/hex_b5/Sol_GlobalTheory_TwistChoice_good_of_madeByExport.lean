-- Prove2me | solution 1 for GlobalTheory.TwistChoice.good_of_madeByExport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:15.816484+00:00
-- url     : https://prove2.me/submissions/d861cf05-a402-46a9-a5c7-95ec301589d7

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_3e.hex_2c.Thm_Formalism_MainNotions_exists_good_of_conditions
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_TwistChoice_exists_basisOf
import Theorems.hex_52.hex_07.Thm_GlobalTheory_TwistChoice_readsAt_of_tie
import Theorems.hex_ac.hex_5d.Thm_GlobalTheory_TwistChoice_th_fg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution {C : NChoice D} {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ} (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0)
    (hS : TwistedPairSettingHyps D) (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) (hG : IsGalois ℚ ↥D.LL0) (ht : NChTie D C)
    (h : MadeByExport C E N0) : TwConjAt D C ∧ ∃ S, TwGoodAt D C ⟨E, N0, S⟩ := by
  obtain ⟨h1, S, h2, h3⟩ := h
  have hW := fun w hw => (readsAt_of_tie ht w).inW1 hG hw
  have hI : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → TwIn.Ok ⟨E, N0, S⟩ (C.twI w) := fun w hw =>
    ⟨hR _ (hW w hw), fun j hj b => h2 w hw j hj b (exists_basisOf D.nexp _ j b _ (th_fg D.nexp E hT _ (hW w hw) j hj b))⟩
  obtain ⟨Q, k, ψ, h4, -⟩ := exists_good_of_conditions D ⟨E, N0, S⟩ C.twI C.sd hconds (fun w hw => hS _ (hW w hw)) hI hW
  exact ⟨h1, S, fun w hw => ⟨hI w hw, h3 w hw ⟨_, _, _, h4 w hw⟩⟩⟩
