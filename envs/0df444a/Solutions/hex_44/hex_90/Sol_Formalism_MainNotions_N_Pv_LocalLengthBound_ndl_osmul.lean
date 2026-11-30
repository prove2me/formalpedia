-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.ndl_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:32.761126+00:00
-- url     : https://prove2.me/submissions/b85bbd5a-191f-456b-8998-520963115229

import Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_32.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ContentBoundLevel
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Theorems.hex_c1.hex_78.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_NDl_DL
import Theorems.hex_22.hex_eb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_osmul_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) {i : ZMod n} (o : O) {x : W.DD T}
    (hx : x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i) : o • x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i := by
  refine ⟨?_, ?_, fun δ hδ => ?_⟩
  · rw [← algebraMap_smul (LetA O n)]; exact (W.N T).smul_mem _ (NDl_N W T hx)
  · rw [osmul_comm W T, (NDl_DL W T hx).1]
  · rw [map_smul, (NDl_DL W T hx).2 δ hδ]
end Formalism.MainNotions.N.Pv.LocalLengthBound
