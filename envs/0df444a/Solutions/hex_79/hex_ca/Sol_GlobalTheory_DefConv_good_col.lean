-- Prove2me | solution 1 for GlobalTheory.DefConv.good_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:55.370195+00:00
-- url     : https://prove2.me/submissions/4484ab9e-99e3-4b07-9d55-339e9200dc3f

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToPairMul
import Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuous
import Definitions.hex_08.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnFundamentalDomain
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_48.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridFiniteDatumVectorThetaFockVacuum
import Definitions.hex_6c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsOfSmoothThetaStable
import Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariantStatement
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRationalStatement
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvarianStatement
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariantStatement
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_81.Thm_GlobalTheory_FunObj_Vol_IsAt_haar_fund
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_00.hex_68.Thm_GlobalTheory_T_thetaKernel_grid_rational_left_invariant
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_thetaKO_continuous_and_rat_invariant
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefConv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)
namespace GlobalTheory.DefConv
theorem _root_.solution {t : T} {j : ℕ} (hj : j < D.R.m) (f : Sch G (.col t j))
    (hf : IsThetaFunO W.ψ (G.pS (.top t j)) (G.pT (.top t j)) f) (hpos : ∀ τ, (gramAt D (G.V (.top j)) τ).PosDef)
    {K : Subgroup (GL (Fin (G.V (.top j)).rank) (Lev.EAf D))} (hM : M.IsAt (.top j) K) : Good W M (.col t j) f := by
  have hr : (Pair.top t j : Pair T).InRange D.R.m := by show j + 1 ≤ D.R.m; omega
  obtain ⟨hc, -⟩ := GlobalTheory.thetaKO_continuous_and_rat_invariant W.ψ _ _ _ _ _ (W.om_is _ hr) f hf
  exact ⟨hc, fun γ hγ γ' hγ' g h => GlobalTheory.T.thetaKernel_grid_rational_left_invariant W _ hr f hf γ hγ γ' hγ' g h, hpos, hM.haar_fund.1, hM.haar_fund.2⟩
end GlobalTheory.DefConv
