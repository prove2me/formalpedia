-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.abs_gaussNorm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:59.977255+00:00
-- url     : https://prove2.me/submissions/c62e73b4-750c-4812-815a-d9e93e71adf5

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_61.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_sub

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (a b : T.AnnCore ρ0 σ0) (r : AnnRad ρ0 σ0) :
    |gaussNorm (T.coeffB (T.coreVal ρ0 σ0 a)) r - gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r| ≤
      dist a b := by
  have hr0 : (0 : ℝ) < r := σ0.2.1.trans_le r.2.1
  have hr1 : (r : ℝ) < 1 := r.2.2.trans_lt ρ0.2.2
  have key : ∀ x y : T.AnnCore ρ0 σ0, gaussNorm (T.coeffB (T.coreVal ρ0 σ0 x)) r ≤
      gaussNorm (T.coeffB (T.coreVal ρ0 σ0 y)) r + dist x y := by
    intro x y
    have e : T.coreVal ρ0 σ0 x = T.coreVal ρ0 σ0 y + T.coreVal ρ0 σ0 (x - y) := by
      rw [coreVal_sub]; ring
    have h1 := (T.convergesAt_coeffB_add hr0 hr1 (T.convergesAt_coreVal y r)
      (T.convergesAt_coreVal (x - y) r)).2
    rw [← e] at h1
    refine h1.trans ((max_le_add_of_nonneg (T.gaussNorm_coreVal_nonneg _ r)
      (T.gaussNorm_coreVal_nonneg _ r)).trans (add_le_add le_rfl ?_))
    rw [dist_annCore]
    exact T.gaussNorm_coreVal_le (x - y) r
  rw [abs_sub_le_iff]
  constructor
  · linarith [key a b]
  · linarith [key b a, dist_comm a b]
end GroundTheory.PAdicHodge.TeichLift
