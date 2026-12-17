-- Prove2me | solution 1 for BorsukRetracts.isANR_of_isANE
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-17T02:17:36.081936+00:00
-- url     : https://prove2.me/submissions/2bfbb1eb-7bcd-40d0-aaab-d7753c1932b9

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

universe u v

open BorsukRetracts

theorem solution {Y : Type u} [TopologicalSpace Y]
    (hYm : ClassMetrizable Y) (hY : IsANE ClassMetrizable.{u} Y) :
    IsANR ClassMetrizable.{u} Y := by
  refine ⟨hYm, ?_⟩
  intro X _ hX e he
  let e' : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨U, hUopen, hU, F, hF⟩ :=
    hY X hX (Set.range e) he.isClosed_range ⟨e'.symm, e'.symm.continuous⟩
  refine ⟨U, hUopen, hU, (⟨e', e'.continuous⟩ : C(Y, Set.range e)).comp F, ?_⟩
  intro a
  change e' (F ⟨a.1, hU a.2⟩) = a
  rw [hF]
  exact e'.apply_symm_apply a
