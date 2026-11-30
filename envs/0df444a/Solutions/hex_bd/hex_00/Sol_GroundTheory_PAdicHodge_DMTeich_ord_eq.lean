-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.ord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:19.840991+00:00
-- url     : https://prove2.me/submissions/b7d33a0c-3cbf-4c8c-bf08-e896045d53d5

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_c1.hex_1f.Thm_GroundTheory_PAdicHodge_DMTeich_unit_form_unique
import Theorems.hex_50.hex_4b.Thm_GroundTheory_PAdicHodge_DMTeich_ord_spec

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} {n : ℤ} {u : Γˣ}
    (h : a = U.ϖ ^ n * algebraMap Γ T.B u) : ord U a = n := by
  have := nontrivial_Γ T
  have ha : a ≠ 0 := by
    rw [h]
    refine mul_ne_zero (zpow_ne_zero _ U.ϖ_ne_zero) ?_
    intro h0
    have := T.algebraMap_injective (h0.trans (map_zero _).symm)
    exact u.ne_zero this
  obtain ⟨u', hu'⟩ := ord_spec ha
  exact unit_form_unique u' u (hu'.symm.trans h)
end GroundTheory.PAdicHodge.DMTeich
