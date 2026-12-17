-- Prove2me | solution 1 for BorsukRetracts.isAR_of_isAE
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-17T02:16:44.192482+00:00
-- url     : https://prove2.me/submissions/32517d37-3008-4199-a36c-7d95ac6c7b89

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

universe u v

open BorsukRetracts

theorem solution {Y : Type u} [TopologicalSpace Y]
    (hYm : ClassMetrizable Y) (hY : IsAE ClassMetrizable.{u} Y) :
    IsAR ClassMetrizable.{u} Y := by
  refine ⟨hYm, ?_⟩
  intro X _ hX e he
  let e' : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨F, hF⟩ := hY X hX (Set.range e) he.isClosed_range ⟨e'.symm, e'.symm.continuous⟩
  refine ⟨(⟨e', e'.continuous⟩ : C(Y, Set.range e)).comp F, ?_⟩
  intro a
  change e' (F a) = a
  rw [hF]
  exact e'.apply_symm_apply a
