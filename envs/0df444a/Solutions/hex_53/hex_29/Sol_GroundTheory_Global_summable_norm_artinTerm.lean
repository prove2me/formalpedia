-- Prove2me | solution 1 for GroundTheory.Global.summable_norm_artinTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:59.850769+00:00
-- url     : https://prove2.me/submissions/5a7dd6ee-bb34-41de-9cb7-1dade2651434

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_b8.hex_23.Thm_GroundTheory_Global_norm_artinTerm_le
import Theorems.hex_da.hex_86.Thm_GroundTheory_Global_summable_artinMajorant
import Theorems.hex_a5.hex_c8.Thm_GroundTheory_Global_exists_norm_le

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
theorem _root_.solution (f : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : HeightOneSpectrum (𝓞 K) × ℕ => ‖artinTerm K L f s p.1 p.2‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
    (fun p => norm_artinTerm_le f hC hs.le le_rfl p.1 p.2) (summable_artinMajorant hC0 hs)
end GroundTheory.Global
