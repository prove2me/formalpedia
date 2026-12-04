-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.nabAtr_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:39:26.888734+00:00
-- url     : https://prove2.me/submissions/305c3fa1-c8df-4b9b-a9e8-5145914da8a6

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b0.hex_4b.Thm_Formalism_L2_Col_dualFr_gLat
import Theorems.hex_3a.hex_ad.Thm_Formalism_L2_Col_nabK_gLat
import Theorems.hex_7e.hex_90.Thm_Formalism_L2_DIV_tauLatG
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
theorem _root_.solution (emb : ι → E →+* K) (lam : ι → DomWeight n)
    (γ : GL (Fin n) E) (M : Submodule (𝓞 E) (Fin n → E)) (x : VV K lam) (hx : x ∈ nabAtr emb lam M) :
    rhoVr emb lam γ x ∈
      nabAtr emb lam (M.map ((Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) E)).restrictScalars (𝓞 E))) := by
  unfold nabAtr
  simp_rw [tauLatG E K ι n emb, Formalism.L2.Col.dualFr_gLat]
  exact (Formalism.L2.Col.nabK_gLat lam _ (invTrK (embGL emb γ))).ge ⟨x, hx, rfl⟩
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
