-- Prove2me | solution 1 for Formalism.L2.G.Oc_rank1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:32.995337+00:00
-- url     : https://prove2.me/submissions/008a902e-d491-495e-9848-1fbdda9de01a

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_90.hex_12.Thm_Formalism_L2_G_mem_Oc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G
theorem _root_.solution (x : Kc p) (_hx : x ≠ 0) : ∃ m : ℕ, (p : Kc p) ^ m / x ∈ Oc p := by
  have halg : IsAlgebraic (WW p) x⁻¹ :=
    (IsFractionRing.isAlgebraic_iff (WW p) (K0 p) (Kc p)).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨a, ha, hint⟩ := halg.exists_integral_multiple
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' a ha
  refine ⟨m, ?_⟩
  rw [mem_Oc]
  have h1 : (p : Kc p) ^ m / x = ((u⁻¹ : (WW p)ˣ) : WW p) • (a • x⁻¹) := by
    rw [smul_smul, hu, mul_comm ((p : WW p) ^ m), ← mul_assoc, Units.inv_mul, one_mul, Algebra.smul_def, map_pow,
      map_natCast, div_eq_mul_inv]
  rw [h1]
  exact hint.smul _
end Formalism.L2.G
