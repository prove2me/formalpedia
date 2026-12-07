-- Prove2me | solution 1 for PositivityTheory.Sph.sphSplit_geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:03:30.43648+00:00
-- url     : https://prove2.me/submissions/33f244dc-c17e-4f2b-9bc9-5df89e788161

import Definitions.hex_44.hex_97.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphSplitOf
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Theorems.hex_11.hex_24.Thm_PositivityTheory_Sph_sphSplit_ne
import Theorems.hex_7e.hex_4f.Thm_GlobalTheory_CompanionTheory_KCoNarrow_irrSt_narrow
import Theorems.hex_17.hex_e1.Thm_PositivityTheory_BernsteinRamification_Close_narrowBern
import Theorems.hex_3f.hex_cb.Thm_PositivityTheory_BernsteinRamification_narrowBern
import Theorems.hex_59.hex_c5.Thm_PositivityTheory_Sph_latSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
namespace PositivityTheory.Sph
theorem _root_.solution : SphSplit :=
  sphSplit_ne (GlobalTheory.CompanionTheory.KCoNarrow.irrSt_narrow PositivityTheory.BernsteinRamification.Close.narrowBern) latSt
end PositivityTheory.Sph
