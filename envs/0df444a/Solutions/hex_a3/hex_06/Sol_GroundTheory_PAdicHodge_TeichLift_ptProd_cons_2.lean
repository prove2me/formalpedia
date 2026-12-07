-- Prove2me | solution 2 for GroundTheory.PAdicHodge.TeichLift.ptProd_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:20:14.970782+00:00
-- url     : https://prove2.me/submissions/7fb810e6-bf0c-4f61-8163-7004737dbf10

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
theorem solution (P : T.Pt) (l : List T.Pt) :
    T.ptProd ρ0 (P :: l) = T.ξExt P.1 ρ0 * T.ptProd ρ0 l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
