-- Prove2me | solution 1 for BorsukRetracts.isAE_unitInterval_normal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:18:40.066747+00:00
-- url     : https://prove2.me/submissions/e0ce7f7b-05cb-45a3-b97d-27dbef8871bb

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v
namespace BorsukRetracts
theorem _root_.solution :
    IsAE (fun (X : Type u) [TopologicalSpace X] => NormalSpace X) (Set.Icc (0 : ℝ) 1) := by
  intro X _ hX A hA f
  haveI := hX
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp f)
  refine ⟨⟨fun x => Set.projIcc 0 1 zero_le_one (g x), continuous_projIcc.comp g.continuous⟩, fun a => ?_⟩
  have := DFunLike.congr_fun hg a
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
  simp only [ContinuousMap.coe_mk, this, Set.projIcc_val]
end BorsukRetracts
