-- Prove2me | solution 1 for GlobalTheory.LevelCompare.Matches.trivAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:39:46.554914+00:00
-- url     : https://prove2.me/submissions/3b1c9f5d-03a6-40bd-a55c-2f9d869384d6

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_fc.hex_a7.Thm_GlobalTheory_LevelCompare_modN_iff
import Theorems.hex_a7.hex_59.Thm_GlobalTheory_LevelCompare_Matches_congSub_iff
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_LevelCompare_level_pos
import Theorems.hex_b4.hex_43.Thm_GlobalTheory_LevelCompare_level_mem
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
namespace Matches
theorem _root_.solution {g : Sim D} {u : Lhat D ≃ₗ[Zhat] Lhat D} (h : Matches g u) (l : Level H) :
    g.TrivAt l ↔ u ∈ trivAt D l := by
  rw [trivAt, Subgroup.mem_inf, h.congSub_iff (level_pos l) (level_mem l),
    h.congSub_iff l.A_pos (Ideal.mem_span_singleton_self _)]
  simp only [Sim.TrivAt, modN_iff]
end Matches
end GlobalTheory.LevelCompare
