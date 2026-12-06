-- Prove2me | solution 1 for GroundTheory.Global.natCard_isConj_mul_natCard_centralizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:05.722593+00:00
-- url     : https://prove2.me/submissions/74e434d8-62ca-4072-9e71-3050ef6cc5a7

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {G : Type*} [Group G]
namespace GroundTheory.Global
theorem _root_.solution (σ : G) :
    Nat.card {τ : G | IsConj σ τ} * Nat.card (Subgroup.centralizer {σ}) = Nat.card G := by
  have horb : MulAction.orbit (ConjAct G) σ = {τ : G | IsConj σ τ} := by
    ext τ
    rw [ConjAct.mem_orbit_conjAct, isConj_comm]
    rfl
  have hstab : Nat.card (Subgroup.centralizer {σ}) =
      Nat.card (MulAction.stabilizer (ConjAct G) σ) :=
    Nat.card_congr (Equiv.subtypeEquiv ConjAct.toConjAct.toEquiv fun g ↦ by
      rw [Subgroup.mem_centralizer_singleton_iff]
      change _ ↔ ConjAct.toConjAct g • σ = σ
      rw [ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul])
  rw [Nat.card_coe_set_eq, ← horb, ← MulAction.index_stabilizer, hstab, mul_comm,
    Subgroup.card_mul_index]
  rfl
end GroundTheory.Global
