-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.baseUnifNrm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:49.807577+00:00
-- url     : https://prove2.me/submissions/e5f38d6a-fb08-4e3d-873f-9a3d38fc18e2

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Theorems.hex_49.hex_a5.Thm_GroundTheory_PAdicHodge_unifNrm_lt_one
import Theorems.hex_aa.hex_74.Thm_GroundTheory_PAdicHodge_unifNrm_pos
import Theorems.hex_e2.hex_3e.Thm_GroundTheory_PAdicHodge_unifNrm_pow_ramificationIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution : baseUnifNrm K (PadicAlgCl p) ≤ 1 := by
  rw [← unifNrm_pow_ramificationIndex (⊥ : IntermediateField K (PadicAlgCl p))]
  exact pow_le_one₀ (unifNrm_pos _).le (unifNrm_lt_one _).le
end GroundTheory.PAdicHodge.SenTateChar
