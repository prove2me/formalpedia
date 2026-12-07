-- Prove2me | solution 2 for GlobalTheory.TwistChoice.buildsChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:17.08519+00:00
-- url     : https://prove2.me/submissions/565817c0-33cd-4c21-abdd-858eee9f952d

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_10.hex_df.Thm_GlobalTheory_TwistChoice_exists_isCharOf
import Theorems.hex_43.hex_33.Thm_GlobalTheory_TwistChoice_Records_good
import Theorems.hex_06.hex_98.Thm_GlobalTheory_TwistChoice_exists_choice
import Theorems.hex_c2.hex_08.Thm_GlobalTheory_TwistChoice_exists_tied_choice
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good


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
namespace GlobalTheory.TwistChoice
theorem _root_.solution (hG : IsGalois ℚ ↥D.LL0) : BuildsChoice D := fun _ _ _ h =>
  ⟨exists_isCharOf hG h, fun hc hr =>
    ⟨let ⟨C, hC⟩ := exists_choice hc h hr; ⟨C, hC, hC.good h⟩, fun _ hψ hl =>
      let ⟨C, h1, hC⟩ := exists_tied_choice hc h hr hψ hl; ⟨C, h1, hC, hC.good h⟩⟩⟩
end GlobalTheory.TwistChoice
