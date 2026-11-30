-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tensor_hom_descends_along_tensor_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:44.88557+00:00
-- url     : https://prove2.me/submissions/ae0c5824-688c-44fb-af98-35e8de9a3220

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_c9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexDescendsNaturalFamily
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Theorems.hex_67.hex_f2.Thm_LateralTheory_EtaleFoundations_TensFam_uniq
import Theorems.hex_6f.hex_0c.Thm_LateralTheory_EtaleFoundations_TensFam_good_exists
import Theorems.hex_57.hex_75.Thm_LateralTheory_EtaleFoundations_TensFam_good_add
import Theorems.hex_eb.hex_3c.Thm_LateralTheory_EtaleFoundations_TensFam_good_zero
import Theorems.hex_7f.hex_cd.Thm_LateralTheory_EtaleFoundations_TensFam_good_nat
import Theorems.hex_a2.hex_5e.Thm_LateralTheory_EtaleFoundations_TensFam_good_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.TensFam
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorComplexDescendsNaturalFamily := by
  intro R S _ _ I J K τ hτ w M b hb
  have ex := good_exists τ hτ w M b hb
  let φ : ∀ U : Scheme.{0}, Sec (K.X w) U →+ Sec M U := fun U =>
    { toFun := fun y => (ex U y).choose
      map_zero' := uniq τ hτ w M b hb (ex U 0).choose_spec (good_zero τ w M b U)
      map_add' := fun y1 y2 => uniq τ hτ w M b hb (ex U _).choose_spec
        (good_add τ w M b hb (ex U y1).choose_spec (ex U y2).choose_spec) }
  refine ⟨φ, fun V U g y => ?_, fun U x => ?_⟩
  · exact uniq τ hτ w M b hb (good_nat τ w M b hb g (ex U y).choose_spec) (ex V _).choose_spec
  · exact uniq τ hτ w M b hb (ex U _).choose_spec (good_lift τ w M b hb U x)
end LateralTheory.EtaleFoundations
