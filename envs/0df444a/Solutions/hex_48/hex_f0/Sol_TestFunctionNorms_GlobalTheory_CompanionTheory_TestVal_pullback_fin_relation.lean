-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.pullback_fin_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:39.898679+00:00
-- url     : https://prove2.me/submissions/60d65487-5f50-4634-9878-ff9e8d00e82f

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_53.hex_2e.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_del_le_nab
import Theorems.hex_5d.hex_23.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nabAtr_map
import Theorems.hex_6e.hex_bf.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_delta_cases
import Theorems.hex_d9.hex_6c.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_latAt_eq
import Theorems.hex_00.hex_7d.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_rhoVr_mul
import Theorems.hex_91.hex_3a.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_mem
import Theorems.hex_c9.hex_1c.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_zero
import Theorems.hex_5f.hex_ae.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_topVal_eq
import Theorems.hex_a6.hex_b4.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_inLat_of_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TestFunctionNorms
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
open TestFunctionNorms.GlobalTheory TestFunctionNorms.GlobalTheory.CompanionTheory TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
theorem _root_.solution {W : G.Weil} (S : GridChoice W Set.univ) (rp : ClassReps G) (w : PlL D) (c : G.ClPlus) (u : WtSp G)
    (hu : u ∈ wLat G (rp.lat c)) (x : FinPt G (.top 0)) :
    InLat _ w 0 (GlobalTheory.SumSize.latAt S (.top 0) x) (topVal S (rp.delta c u) x) := by
  rw [topVal_eq]
  refine inLat_of_mem _ w ?_
  rcases delta_cases rp c u (finG (Xp G) x) with h0 | ⟨γ, k, hk, hx, e⟩
  · rw [h0]
    rw [castVV_zero, map_zero]
    exact zero_mem _
  · rw [e, show rhoW G γ u = rhoVr (labLL D) (LaP G) γ.1 u from rfl, castVV_rhoVr_mul, latAt_eq S rp c x γ hk hx]
    exact castVV_mem _ (nabAtr_map _ _ _ _ _ (del_le_nab _ _ _ hu))
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
