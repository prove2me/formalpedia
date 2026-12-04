-- Prove2me | solution 1 for GroundTheory.Global.Artin.artinL_leftRegular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:04.774646+00:00
-- url     : https://prove2.me/submissions/70a6c0b9-1296-4dbc-be7b-bb77cbcc40f3

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Theorems.hex_b9.hex_a7.Thm_GroundTheory_Global_Artin_dedekindZeta_congr
import Theorems.hex_74.hex_25.Thm_GroundTheory_Global_Artin_indFun_bot_one
import Theorems.hex_2c.hex_d9.Thm_GroundTheory_Global_Artin_fixedFieldFun_one
import Theorems.hex_e2.hex_cf.Thm_GroundTheory_Global_Artin_artinL_indFun
import Theorems.hex_c3.hex_f5.Thm_GroundTheory_Global_artinL_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global.Artin
theorem _root_.solution [Fintype Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    artinL K L (Representation.leftRegular ℂ Gal(L/K)).character s = dedekindZeta L s := by
  classical
  have h1 : IsClassFun (1 : (⊥ : Subgroup Gal(L/K)) → ℂ) := fun _ _ ↦ rfl
  rw [← indFun_bot_one, artinL_indFun (⊥ : Subgroup Gal(L/K)) h1 hs, fixedFieldFun_one,
    artinL_one hs]
  exact congrFun (dedekindZeta_congr ((equivOfEq (fixedField_bot (F := K) (E := L))).trans
    topEquiv).toRingEquiv) s
end GroundTheory.Global.Artin
