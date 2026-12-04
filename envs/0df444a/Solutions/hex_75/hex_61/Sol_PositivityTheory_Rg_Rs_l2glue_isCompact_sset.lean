-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.l2glue.isCompact_sset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:47.306655+00:00
-- url     : https://prove2.me/submissions/0b3e4130-85df-4a1e-a7f7-90a254870359

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.l2glue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.l2glue
theorem _root_.solution (r : ℕ) (t : ℝ) {D : Set (UPos n r → AdeleRing (𝓞 K) K)}
    {Q : Set (AdelicGLn.AdelicGL K n)} (hD : IsCompact D) (hQ : IsCompact Q) : IsCompact (sset K n r t D Q) :=
  (hD.prod hQ).image ((continuous_unipGL.comp continuous_fst).mul continuous_const |>.mul continuous_snd)
end PositivityTheory.Rg.Rs.l2glue
