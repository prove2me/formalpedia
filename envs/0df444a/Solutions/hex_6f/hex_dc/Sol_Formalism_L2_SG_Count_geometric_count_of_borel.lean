-- Prove2me | solution 1 for Formalism.L2.SG.Count.geometric_count_of_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:35.14077+00:00
-- url     : https://prove2.me/submissions/b7b4035c-9717-4490-9523-4011d5e32980

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_6e.hex_e1.Thm_Formalism_L2_SG_Count_allCount_of_latCount
import Theorems.hex_6b.hex_a0.Thm_Formalism_L2_SG_Count_finVol_of_hypB
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution (hB : LitS.BorelFinVol) (hL : ∀ I : AutInst, LatCount I) (hT : LitS.ReductionTau)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {A C cb cε Cv Cd Cq : ℝ}
    (hG : ∀ X : CData, X.HypC n₀ A C cb → GeoS X cε Cv Cd Cq) : VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq := by
  intro X hX
  have hn : 1 ≤ X.I.n := le_trans hn₀ hX.1.1.1
  exact ⟨finVol_of_hypB hB X hX.1, allCount_of_latCount X (hL X.I) fun x => ((hT X.I hn).2 x).1, hG X hX⟩
end Formalism.L2.SG.Count
