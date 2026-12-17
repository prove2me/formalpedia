-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.archIntegrableOn_of_resK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:01.463946+00:00
-- url     : https://prove2.me/submissions/b97b7234-8d48-4dd5-8e70-b173b4ac25ee

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_8b.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionaryStatement
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothWeightPullbackIsPotentialStatement
import Definitions.hex_a0.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalSectionFiniteOpenCoverStatement
import Definitions.hex_be.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogNormContinuousOffDivisorStatement
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_90.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulticonePointDescendsToSubvarietyStatement
import Definitions.hex_25.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbitStatement
import Definitions.hex_4a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbitStatement
import Definitions.hex_67.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSectionStatement
import Definitions.hex_12.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroLocusRegularFunctionNullStatement
import Definitions.hex_32.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureZeroSetAvoidedByHolomorphicMapStatement
import Definitions.hex_20.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypersurfaceComplexPointsMeasurableNullStatement
import Definitions.hex_49.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothWeightsIntegralPullbackFormulaStatement
import Definitions.hex_ed.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegrableOn
import Theorems.hex_58.hex_20.Thm_GlobalTheory_CompanionTheory_ArchI_exists_modif
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_CompanionTheory_ArchI_integrableOn_of_modif
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a9.hex_a0.Thm_GlobalTheory_IsArithVar_compactSpace
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ
open GlobalTheory.CompanionTheory.ArchI
namespace GlobalTheory.CompanionTheory.MixZ
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ArchIntegrableOn := by
  intro hK m n N M X _ i _ D hX r hr σ
  obtain rfl : σ = σ₀ := Subsingleton.elim _ _
  obtain ⟨T, _, _, _, A, F, Z, hF, H, hZ, hZ0, hs, hi⟩ := exists_modif hK m n X i D hX
  have := hX.compactSpace σ₀
  exact ⟨integrableOn_of_modif A F hF H Z hZ hZ0 hs hi _ ((N.restr i).cInf σ₀) _ ((M.restr i).cInf σ₀) hr 1,
    integrableOn_of_modif A F hF H Z hZ hZ0 hs hi _ ((N.restr i).cInf σ₀) _ ((M.restr i).cInf σ₀) hr (-1)⟩
end GlobalTheory.CompanionTheory.MixZ
