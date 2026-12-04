-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.perp_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:53:41.51153+00:00
-- url     : https://prove2.me/submissions/9d7d0000-4f80-4782-9470-df725b714f2b

import Definitions.hex_a4.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_AvNonneg
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlace
import Mathlib
import Definitions.hex_b6.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorOpenCompactStatement
import Definitions.hex_8d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexAnnihilatorsDualityStatement
import Definitions.hex_ec.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnihilatorWithinNhdsStatement
import Definitions.hex_fe.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactLatticeContainingStatement
import Definitions.hex_11.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_DualMeasure
import Definitions.hex_82.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_SecondCountableTopologyAndT2Space
import Definitions.hex_19.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContinuousSectionVecMulOrbitStatement
import Definitions.hex_19.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyHaarDetEqOneNearOneStatement
import Definitions.hex_d6.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSubgroupRelIndexMulStatement
import Definitions.hex_54.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGLLastBasisVecMulEqStatement
import Definitions.hex_9d.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteImageCompactOpenQuotient
import Definitions.hex_33.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_MeasurableSpaceSecondLift
import Theorems.hex_9b.hex_05.Thm_GlobalTheory_T_annihilator_open_compact
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.SplitWeil GlobalTheory.BZMir Filter
open scoped Topology ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {n : ℕ}
namespace PositivityTheory.RgUd.Form.U.Lift2
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {A : AddSubgroup (Fin n → k)} (hA : Lat A) :
    IsCompact (perp ψ A : Set (Fin n → k)) := (GlobalTheory.T.annihilator_open_compact k ψ hψ hψ1 n A hA.1 hA.2).2
end PositivityTheory.RgUd.Form.U.Lift2
