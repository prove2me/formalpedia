-- Prove2me | solution 1 for GlobalTheory.TwistChoice.buildsChoice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:40:31.611882+00:00
-- url     : https://prove2.me/submissions/da5eb91f-6784-4a76-af2b-544ce891699d

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_43.hex_33.Thm_GlobalTheory_TwistChoice_Records_good
import Theorems.hex_06.hex_98.Thm_GlobalTheory_TwistChoice_exists_choice
import Theorems.hex_10.hex_df.Thm_GlobalTheory_TwistChoice_exists_isCharOf
import Theorems.hex_c2.hex_08.Thm_GlobalTheory_TwistChoice_exists_tied_choice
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
theorem solution (hG : IsGalois ℚ ↥D.LL0) : BuildsChoice D := by
  exact fun _ _ _ h =>
  ⟨exists_isCharOf hG h, fun hc hr =>
    ⟨let ⟨C, hC⟩ := exists_choice hc h hr; ⟨C, hC, hC.good h⟩, fun _ hψ hl =>
      let ⟨C, h1, hC⟩ := exists_tied_choice hc h hr hψ hl; ⟨C, h1, hC, hC.good h⟩⟩⟩
