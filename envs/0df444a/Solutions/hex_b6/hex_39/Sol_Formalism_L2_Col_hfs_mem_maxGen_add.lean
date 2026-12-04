-- Prove2me | solution 1 for Formalism.L2.Col.hfs_mem_maxGen_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:49.245078+00:00
-- url     : https://prove2.me/submissions/066a7390-a544-4ce3-bcb8-82750ca73984

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution {g h : Module.End L W} (hgh : Commute g h) {a b : L} {v : W}
    (hg : v ∈ g.maxGenEigenspace a) (hh : v ∈ h.maxGenEigenspace b) : v ∈ (g + h).maxGenEigenspace (a + b) := by
  rw [Module.End.mem_maxGenEigenspace] at hg hh ⊢
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hh
  have hNM : Commute (g - a • (1 : Module.End L W)) (h - b • (1 : Module.End L W)) :=
    (hgh.sub_right ((Commute.one_right g).smul_right b)).sub_left (((Commute.one_left _).smul_left a))
  refine ⟨k + l, ?_⟩
  have e : g + h - (a + b) • (1 : Module.End L W) = (g - a • (1 : Module.End L W)) + (h - b • (1 : Module.End L W)) := by
    rw [add_smul]; abel
  rw [e, hNM.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
  refine (congrArg _ ?_).trans (nsmul_zero _)
  by_cases hmk : k ≤ m
  · have h0 : ((g - a • (1 : Module.End L W)) ^ m) v = 0 := by
      rw [← Nat.sub_add_cancel hmk, pow_add, Module.End.mul_apply, hk, map_zero]
    rw [(hNM.pow_pow m (k + l - m)).eq, Module.End.mul_apply, h0, map_zero]
  · have h0 : ((h - b • (1 : Module.End L W)) ^ (k + l - m)) v = 0 := by
      rw [← Nat.sub_add_cancel (show l ≤ k + l - m by omega), pow_add, Module.End.mul_apply, hl, map_zero]
    rw [Module.End.mul_apply, h0, map_zero]
end Formalism.L2.Col
