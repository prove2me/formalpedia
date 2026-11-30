-- Prove2me | solution 1 for GlobalTheory.T.colonIdeal_map_expand_le_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:49.513521+00:00
-- url     : https://prove2.me/submissions/6eb6e447-64ed-4132-a71c-c12ebb284506

import Mathlib
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobenius
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobeniusStatement
import Theorems.hex_8b.hex_b2.Thm_GlobalTheory_LiftCoker_colon_map_expand_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] (G : Matrix κ ι K⟦X⟧), (colon O K G).map (PowerSeries.expand l (Fact.out : l.Prime).ne_zero) ≤ colon O K (G.map (frob K l)) := by
  first | exact @GlobalTheory.LiftCoker.colon_map_expand_le | exact GlobalTheory.LiftCoker.colon_map_expand_le | (intros; apply GlobalTheory.LiftCoker.colon_map_expand_le <;> assumption)
end _root_.GlobalTheory.T
