-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities.SecondTwistCrystallineSmall.le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:34:10.504399+00:00
-- url     : https://prove2.me/submissions/798935ed-011d-43f2-bb6b-07a427f201b8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW
variable (D : D7)
variable {D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities
namespace SecondTwistCrystallineSmall
theorem _root_.solution {L : SizeData₂ D} (h : SecondTwistCrystallineSmall L) : SecondTwistCrystallineAtMost L :=
  fun hs i r ρ π hS w hw =>
    ⟨(h hs i r ρ π hS w hw).1, fun τ => ⟨((h hs i r ρ π hS w hw).2 τ).1, ((h hs i r ρ π hS w hw).2 τ).2.le⟩⟩
end SecondTwistCrystallineSmall
end GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities
