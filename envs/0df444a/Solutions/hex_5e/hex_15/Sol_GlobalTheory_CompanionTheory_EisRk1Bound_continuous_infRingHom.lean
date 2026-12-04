-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Bound.continuous_infRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:59:35.092158+00:00
-- url     : https://prove2.me/submissions/aabb7895-8ff0-431f-bba2-cd2c101be7ee

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Bound
theorem _root_.solution : Continuous (infRingHom (K := K)) := by
  exact (GroundTheory.Global.homeomorphMixedSpace K).continuous.comp continuous_fst
end GlobalTheory.CompanionTheory.EisRk1Bound
