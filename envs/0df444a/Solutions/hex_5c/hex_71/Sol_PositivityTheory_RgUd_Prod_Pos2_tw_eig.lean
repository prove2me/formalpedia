-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.tw_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:18:55.312809+00:00
-- url     : https://prove2.me/submissions/50f49d8f-5e08-4de3-bb9f-d7fee6c68d02

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_bb.hex_4e.Thm_PositivityTheory_RgUd_Prod_Pos2_tw_apply
import Theorems.hex_ec.hex_0c.Thm_PositivityTheory_RgUd_Prod_Pos2_norm_dpow_sc
import Theorems.hex_76.hex_1b.Thm_Formalism_DivisionValues_Rb_tw_apply
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution {n : ℕ} (A : GRep k n) (s : ℝ) (x : kˣ) (d : ℂ) (a : A.V) (h : A.ρ (sc n x) a = d • a) :
    (A.tw s).ρ (sc n x) a = (((dpow n s (sc n x) : ℂˣ) : ℂ) * d) • a ∧
      ‖((dpow n s (sc n x) : ℂˣ) : ℂ) * d‖ = ‖d‖ * nabs k x ^ ((n : ℝ) * s) := by
  refine ⟨by rw [tw_apply, h, smul_smul], by rw [norm_mul, norm_dpow_sc, mul_comm]⟩
end PositivityTheory.RgUd.Prod.Pos2
