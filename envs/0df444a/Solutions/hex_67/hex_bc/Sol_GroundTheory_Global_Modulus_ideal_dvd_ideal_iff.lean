-- Prove2me | solution 1 for GroundTheory.Global.Modulus.ideal_dvd_ideal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:10.705115+00:00
-- url     : https://prove2.me/submissions/a15aacce-a0da-4231-b23b-c7dba1ea2d37

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Theorems.hex_e2.hex_b4.Thm_GroundTheory_Global_Modulus_finite_support_exponent
import Theorems.hex_6a.hex_c8.Thm_GroundTheory_Global_finprod_asIdeal_pow_dvd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
namespace GroundTheory.Global.Modulus
theorem _root_.solution {𝔪 𝔫 : Modulus K} :
    𝔪.ideal ∣ 𝔫.ideal ↔ ∀ v, 𝔪.exponent v ≤ 𝔫.exponent v := by
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity 𝔪.ideal_ne_bot]
  exact finprod_asIdeal_pow_dvd_iff 𝔪.finite_support_exponent 𝔫.ideal_ne_bot
end GroundTheory.Global.Modulus
