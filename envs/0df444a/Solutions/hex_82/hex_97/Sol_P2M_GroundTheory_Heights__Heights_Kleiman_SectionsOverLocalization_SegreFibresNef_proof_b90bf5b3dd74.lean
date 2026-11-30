-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibresNef_proof_b90bf5b3dd74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:40.990754+00:00
-- url     : https://prove2.me/submissions/da2e5e7d-b18a-450a-80d0-4fc037e7215c

import Mathlib
import Definitions.hex_2b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTail
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_3b.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
import Definitions.hex_63.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideSide
import Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
import Theorems.hex_25.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFibresNef_of_map_89505145f2f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreFibresNef
theorem _root_.solution (hA : SegreLiftComap.Statement) (hB : SegreLiftPrime.Statement)
    (hC : SegreLiftRelDim.Statement) (hN : SegreLiftIntNum.Statement)
    (hD : SegreFibreIdeal.Statement) : SegreFibresNef.Statement := by
  intro O _ _ _ Ω _ _ _ _ K _ _ ι _ y _ β
  exact ⟨segreFibresNef_of_map hA hB hC hN hD O Ω _ (IsLocalRing.residue O) K ι y β,
    segreFibresNef_of_map hA hB hC hN hD O Ω _ (algebraMap O (FractionRing O)) K ι y β⟩
end SegreFibresNef
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
