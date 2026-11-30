-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:48:18.355154+00:00
-- url     : https://prove2.me/submissions/433c1446-517d-4306-b64e-1d30c2ae3ba0

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_6d.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_one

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
theorem _root_.solution (r : AnnRad ρ0 σ0) (x : T.Ann ρ0 σ0) (n : ℕ) :
    T.annNorm ρ0 σ0 r (x ^ n) = T.annNorm ρ0 σ0 r x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, annNorm_one]
  | succ n ih => rw [pow_succ, annNorm_mul, ih, pow_succ]
end GroundTheory.PAdicHodge.TeichLift
