-- Prove2me | solution 1 for GroundTheory.Global.hasSum_artinTerm_artinLogL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:50.564545+00:00
-- url     : https://prove2.me/submissions/ef265979-83ec-4c0b-994d-b13a8aac8d54

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_5f.hex_d8.Thm_GroundTheory_Global_summable_artinTerm
import Theorems.hex_11.hex_68.Thm_GroundTheory_Global_hasSum_artinLocalLog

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
    HasSum (fun p : HeightOneSpectrum (𝓞 K) × ℕ => artinTerm K L f s p.1 p.2)
      (artinLogL K L f s) := by
  have h := (summable_artinTerm f hs).hasSum
  have h2 := h.prod_fiberwise fun v => hasSum_artinLocalLog f hs v
  rw [artinLogL, h2.tsum_eq]
  exact h
end GroundTheory.Global
