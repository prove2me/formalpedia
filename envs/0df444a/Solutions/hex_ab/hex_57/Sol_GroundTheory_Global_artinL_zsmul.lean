-- Prove2me | solution 1 for GroundTheory.Global.artinL_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:59:22.593244+00:00
-- url     : https://prove2.me/submissions/af745b08-fd45-4212-a467-4bb0195b1b55

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_37.hex_84.Thm_GroundTheory_Global_artinL_neg
import Theorems.hex_84.hex_9e.Thm_GroundTheory_Global_artinL_nsmul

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
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) (f : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinL K L (n • f) s = artinL K L f s ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, artinL_nsmul k f hs, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, artinL_neg _ hs, artinL_nsmul k f hs, zpow_neg, zpow_natCast]
end GroundTheory.Global
