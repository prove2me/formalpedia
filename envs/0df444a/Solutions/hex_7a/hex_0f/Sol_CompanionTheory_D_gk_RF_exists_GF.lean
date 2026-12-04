-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.exists_GF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:41.447408+00:00
-- url     : https://prove2.me/submissions/bccf1a4c-2377-4935-9715-fafb78044310

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_cc.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdelClassFin
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_08.hex_c1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_PBAdel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Matrix NumberField
open scoped ENNReal Pointwise InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.MainNotions.LeviCoordinates
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (I : AutInst) (x : I.Gf) (hx : x ∈ PI.AdelClassFin.GFf I) : ∃ g : I.Ginf, (g, x) ∈ I.GFset := by
  obtain ⟨γ, hγ, h⟩ := hx
  exact ⟨fun v => Formalism.L2.S.S7.DensRat.ratReal I γ hγ v, γ, hγ, fun _ => rfl, h⟩
end CompanionTheory.D.gk.RF
