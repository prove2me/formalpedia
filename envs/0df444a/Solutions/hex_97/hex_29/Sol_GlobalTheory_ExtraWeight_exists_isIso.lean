-- Prove2me | solution 1 for GlobalTheory.ExtraWeight.exists_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:38:11.868086+00:00
-- url     : https://prove2.me/submissions/676677c6-da3e-4dbe-ad7b-3dc5674e9f44

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NonemptyTorusAt
import Definitions.hex_73.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsRankOneCuspDataLogBounds
import Definitions.hex_7f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaBound
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_b2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSmulMemLattice
import Definitions.hex_1e.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Parity
import Definitions.hex_df.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjHalfIntegralGenerator
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjCmHalfIntegralGeneratorEqOneSub
import Theorems.hex_f0.hex_9b.Thm_GlobalTheory_ExtraWeight_exists_multiple_mem
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_ExtraWeight_herm_smul_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open GlobalTheory GlobalTheory.ExtraWeight
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) {ρ : ℕ} (cu : FJ.CuspFD X ρ) (hρ : 0 < ρ) :
    ∃ ξ : Fin r → E, X.IsIso ξ := by
  obtain ⟨c, hc, hm⟩ := exists_multiple_mem X (cu.e ⟨0, hρ⟩)
  refine ⟨_, hm, by rw [herm_smul_smul, cu.iso, mul_zero], ?_⟩
  exact smul_ne_zero (by simpa using hc) (cu.ind.ne_zero _)
