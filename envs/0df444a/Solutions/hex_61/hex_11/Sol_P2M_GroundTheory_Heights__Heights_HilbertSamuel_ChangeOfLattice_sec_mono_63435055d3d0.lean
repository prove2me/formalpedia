-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_mono_63435055d3d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:42.228566+00:00
-- url     : https://prove2.me/submissions/f13e44a9-a8ff-4d47-b059-caab94690d8d

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Theorems.hex_50.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
theorem _root_.solution {x x' : J → Ω}
    (h : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range x')) (n : ℕ) :
    sec ℤ x n ≤ sec ℤ x' n := by
  rw [sec_eq_pow, sec_eq_pow]
  exact pow_le_pow_left' h n
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
