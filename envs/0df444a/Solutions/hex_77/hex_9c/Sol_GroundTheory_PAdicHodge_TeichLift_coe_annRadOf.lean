-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:28.550709+00:00
-- url     : https://prove2.me/submissions/7fa7fefc-8bef-4085-aa53-8428880b911b

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn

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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} (σ1 : Set.Ioc (0 : ℝ) ρ1) (h : (ρ1 : ℝ) ≤ ρ0)
variable {σ1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (hσ : (σ0 : ℝ) ≤ σ1) (r : AnnRad ρ1 σ1) :
    ((annRadOf h hσ r : AnnRad ρ0 σ0) : ℝ) = r := rfl
end GroundTheory.PAdicHodge.TeichLift
