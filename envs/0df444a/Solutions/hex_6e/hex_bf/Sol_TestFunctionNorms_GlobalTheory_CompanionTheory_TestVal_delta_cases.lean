-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.delta_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:02.534888+00:00
-- url     : https://prove2.me/submissions/3ddec61e-cc4c-48e5-9a95-24809a60fb82

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_28.hex_d4.Thm_GlobalTheory_FunObj_ClassReps_neat
import Theorems.hex_dc.hex_f8.Thm_GlobalTheory_FunObj_deltaForm_eq_zero
import Theorems.hex_99.hex_91.Thm_GlobalTheory_FunObj_deltaForm_right
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
theorem _root_.solution (rp : ClassReps G) (c : G.ClPlus) (v : WtSp G) (g : GLf G) :
    rp.delta c v g = 0 ∨ ∃ (γ : UR D.sp.cm (Xp G).gram) (k : GLf G), k ∈ G.Kplus ∧ g = ratIn G γ * (rp.x c : GLf G) * k ∧
      rp.delta c v g = rhoW G γ v := by
  by_cases h : ∃ (γ : UR D.sp.cm (Xp G).gram), ∃ k ∈ G.Kplus, g = ratIn G γ * (rp.x c : GLf G) * k
  · obtain ⟨γ, k, hk, rfl⟩ := h
    refine Or.inr ⟨γ, k, hk, rfl, ?_⟩
    unfold ClassReps.delta
    rw [deltaForm_right _ _ _ _ _ _ hk, deltaForm_left, deltaForm_self _ _ _ _ _ (ClassReps.neat rp c)]
  · exact Or.inl (deltaForm_eq_zero _ _ _ _ _ _ fun γ u hu he => h ⟨γ, u, hu, he⟩)
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
