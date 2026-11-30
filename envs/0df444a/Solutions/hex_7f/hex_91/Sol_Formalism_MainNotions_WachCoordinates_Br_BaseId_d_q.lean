-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.BaseId.d_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:01:01.141658+00:00
-- url     : https://prove2.me/submissions/5f422645-17f9-4fa9-9ef1-4cc2436dc974

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Theorems.hex_f5.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_X
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.WachCoordinates.Br
namespace BaseId
theorem _root_.solution (I : BaseId W) : I.d I.Bs.q = qP W := by
  unfold Formalism.ExponentWindows.E.Base.q qP
  rw [map_add, I.d_X, I.d_C, I.ℓ_eq, map_natCast]
end BaseId
end Formalism.MainNotions.WachCoordinates.Br
