-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.del_le_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:51:20.555716+00:00
-- url     : https://prove2.me/submissions/1ab4e9a3-97ef-4f1e-9f65-8d053f008cd2

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_19.hex_5a.Thm_Formalism_L2_DIV_delStd_le_nabStd
import Theorems.hex_31.hex_5a.Thm_Formalism_L2_DIV_transLat_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
theorem _root_.solution (emb : ι → E →+* K) (lam : ι → DomWeight n) (M : Submodule (𝓞 E) (Fin n → E)) {x : VV K lam}
    (hx : x ∈ delAtr emb lam M) : x ∈ nabAtr emb lam M :=
  transLat_mono lam (delStd_le_nabStd K lam) _ hx
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
