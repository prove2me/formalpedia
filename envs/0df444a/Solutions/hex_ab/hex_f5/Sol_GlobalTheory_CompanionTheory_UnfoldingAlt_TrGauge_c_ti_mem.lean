-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.c_ti_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:17.386731+00:00
-- url     : https://prove2.me/submissions/b7031981-9de4-4c2e-b8eb-2a03afdbc76a

import Mathlib
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d4.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecay
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_weyl_delta_ti_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
theorem _root_.solution {k : G3} (hk : k ∈ (maxCompact : Subgroup G3)) :
    (w3 : G3) * ti (dia dl3) * ti k ∈ (maxCompact : Subgroup G3) :=
  mul_mem (mul_mem GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact.1 (GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact.2.2.2.2.1 _ GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact.2.1))
    (GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact.2.2.2.2.1 _ hk)
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
