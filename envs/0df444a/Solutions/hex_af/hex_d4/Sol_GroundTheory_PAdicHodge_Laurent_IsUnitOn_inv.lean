-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.IsUnitOn.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:58.207169+00:00
-- url     : https://prove2.me/submissions/c3c63e3c-fb8d-4e86-b687-02914961784c

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_db.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_isUnitOn_of_cmul_eq_one
import Theorems.hex_51.hex_24.Thm_GroundTheory_PAdicHodge_Laurent_invDom_spec
import Theorems.hex_52.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_unique_dominant_of_lowIndex_eq_highIndex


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
namespace IsUnitOn
theorem _root_.solution (hr : 0 < r) (hrs : r ≤ s) (ha : IsUnitOn a r s) :
    IsUnitOn (invDom a (lowIndex a r)) r s ∧
      Laurent.cmul a (invDom a (lowIndex a r)) = Pi.single 0 1 := by
  have hspec : ∀ ρ ∈ Set.Icc r s, ConvergesAt (invDom a (lowIndex a r)) ρ ∧
      Laurent.cmul a (invDom a (lowIndex a r)) = Pi.single 0 1 := fun ρ hρ =>
    invDom_spec (hr.trans_le hρ.1) (ha.1 ρ hρ) ha.2.1
      (unique_dominant_of_lowIndex_eq_highIndex hr ha.1 ha.2.1 ha.2.2 hρ)
  have h1 := (hspec r ⟨le_rfl, hrs⟩).2
  exact ⟨(isUnitOn_of_cmul_eq_one hr hrs ha.1 (fun ρ hρ => (hspec ρ hρ).1) h1).2, h1⟩
end IsUnitOn
end GroundTheory.PAdicHodge.Laurent
