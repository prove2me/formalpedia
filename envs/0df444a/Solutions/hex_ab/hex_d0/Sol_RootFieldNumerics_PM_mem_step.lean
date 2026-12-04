-- Prove2me | solution 1 for RootFieldNumerics.PM.mem_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:21:21.713568+00:00
-- url     : https://prove2.me/submissions/47cac077-2568-482c-a8c2-e92ae90212a9

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM
namespace RootFieldNumerics.PM
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (x : Fin m → W) (i : Fin m) : x i ∈ flagStep ℂ x m :=
  Submodule.subset_span ⟨i, i.2, rfl⟩
end RootFieldNumerics.PM
