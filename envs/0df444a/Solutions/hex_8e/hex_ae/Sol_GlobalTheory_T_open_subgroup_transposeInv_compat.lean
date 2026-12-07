-- Prove2me | solution 1 for GlobalTheory.T.open_subgroup_transposeInv_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:39.993126+00:00
-- url     : https://prove2.me/submissions/d712691b-edf4-469f-8d3c-a76ddc26589d

import Mathlib
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_5b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompatStatement
import Theorems.hex_24.hex_91.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_ti_level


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ U₀ : OpenSubgroup (AdelicGLn.FiniteAdelicGL ℚ 3), ∃ U₁ : OpenSubgroup (AdelicGLn.FiniteAdelicGL ℚ 3),
  ∀ u ∈ U₁, ∃ u' ∈ U₀, ∀ g : G3, ti (g * finEmb ℚ 3 u) = ti g * finEmb ℚ 3 u' := by
  first | exact @GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_level | exact GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_level | (intros; apply GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_level <;> assumption)
end _root_.GlobalTheory.T
