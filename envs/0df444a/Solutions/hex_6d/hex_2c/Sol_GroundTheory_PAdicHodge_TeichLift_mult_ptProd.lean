-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_ptProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:18.796046+00:00
-- url     : https://prove2.me/submissions/2af9a11e-7011-47da-ae7e-2ae76b8c3c8b

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_42.hex_74.Thm_GroundTheory_PAdicHodge_TeichLift_mult_mul
import Theorems.hex_eb.hex_94.Thm_GroundTheory_PAdicHodge_TeichLift_mult_one
import Theorems.hex_c7.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_mult_ptExt
import Theorems.hex_16.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_ptExt_ne_zero
import Theorems.hex_a3.hex_06.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_cons
import Theorems.hex_97.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_ne_zero
import Theorems.hex_d6.hex_66.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_nil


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (l : List T.Pt) {r : ℝ} (hr : 0 < r ∧ r < ρ0) (hl : ∀ P ∈ l, T.ptRad P.1 = r) :
    T.mult (T.ptProd ρ0 l) r = l.length := by
  induction l with
  | nil =>
    rw [ptProd_nil, T.mult_one hr]; rfl
  | cons P l ih =>
    rw [ptProd_cons, T.mult_mul (T.ptExt_ne_zero P.2) (T.ptProd_ne_zero l) hr,
      T.mult_ptExt P.2 hr, if_pos (hl P List.mem_cons_self).symm,
      ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ), List.length_cons]
    push_cast; ring
end GroundTheory.PAdicHodge.TeichLift
