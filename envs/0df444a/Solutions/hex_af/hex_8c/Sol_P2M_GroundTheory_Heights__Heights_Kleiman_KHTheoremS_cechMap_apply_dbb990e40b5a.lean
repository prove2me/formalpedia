-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechMap_apply_dbb990e40b5a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:48:22.526126+00:00
-- url     : https://prove2.me/submissions/9d878626-a8b2-4d02-93b7-25382f71f566

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [AddCommGroup N]
    [Module (MRingOver S ι) N] (g : M →ₗ[MRingOver S ι] N) (n : ℕ) (z : KH.CechC S ι M n) (I : KH.Cell K ι n) :
    KH.cechMap S ι g n z I = lmap (KH.cellMon S I.1) g (z I) := rfl
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
