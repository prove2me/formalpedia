-- Prove2me | solution 1 for BorsukRetracts.isAE_real_normal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:17:44.419343+00:00
-- url     : https://prove2.me/submissions/91022b89-f014-4c96-ad1c-5db8ac9b2799

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v
namespace BorsukRetracts
theorem _root_.solution :
    IsAE (fun (X : Type u) [TopologicalSpace X] => NormalSpace X) ℝ := by
  intro X _ hX A hA f
  haveI := hX
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA f
  exact ⟨g, fun a => DFunLike.congr_fun hg a⟩
end BorsukRetracts
