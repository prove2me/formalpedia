-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.normProd_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:33.271933+00:00
-- url     : https://prove2.me/submissions/563f2b70-a9a3-4a68-ac7f-d359f9a29f4a

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_86.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_eq
import Theorems.hex_35.hex_d9.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_eq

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (l : List T.Pt) (x : T.RobbaExt ρ0) :
    T.normProd ρ0 l ∣ x ↔ T.ptProd ρ0 l ∣ x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨T.unitProd ρ0 l * y, by rw [normProd_eq, mul_assoc]⟩
  · rintro ⟨y, rfl⟩; exact ⟨T.unitProdInv ρ0 l * y, by rw [ptProd_eq, mul_assoc]⟩
end GroundTheory.PAdicHodge.TeichLift
