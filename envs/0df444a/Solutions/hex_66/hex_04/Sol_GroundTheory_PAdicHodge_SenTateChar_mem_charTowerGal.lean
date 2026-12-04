-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.mem_charTowerGal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:32.362195+00:00
-- url     : https://prove2.me/submissions/b0b3d5e4-f32f-40d3-a2a4-c8a6c9e417df

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower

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
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {k : ℕ} {σ : Gal(PadicAlgCl p/K)} : σ ∈ charTowerGal η k ↔ η σ ∈ unitsOneAdd p k :=
  Iff.rfl
end GroundTheory.PAdicHodge.SenTateChar
