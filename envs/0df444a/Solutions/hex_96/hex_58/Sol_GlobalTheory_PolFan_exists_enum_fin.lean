-- Prove2me | solution 1 for GlobalTheory.PolFan.exists_enum_fin
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:23:18.145574+00:00
-- url     : https://prove2.me/submissions/8b7b946f-ef19-4254-8147-b87991a8ec29

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
theorem _root_.solution {n : ℕ} (P : Fin n → Prop) :
    ∃ (p : ℕ) (e : Fin p ↪ Fin n), ∀ k, P k ↔ k ∈ Set.range e := by
  classical
  let s := Finset.univ.filter P
  refine ⟨s.card, (s.orderEmbOfFin rfl).toEmbedding, fun k => ?_⟩
  show P k ↔ k ∈ Set.range (s.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  simp [s]
