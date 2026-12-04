-- Prove2me | solution 1 for GlobalTheory.RowTest.exists_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:56.4188+00:00
-- url     : https://prove2.me/submissions/c5817f8c-dd62-4a71-9863-2ea97f5d7355

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_6c.hex_1c.Thm_GlobalTheory_RowTest_exists_match_over
import Theorems.hex_7d.hex_0b.Thm_GlobalTheory_FunObj_TestLatModel_exists_testLat
import Theorems.hex_f6.hex_07.Thm_GlobalTheory_FunObj_Vol_Is_isRow
import Theorems.hex_1b.hex_46.Thm_GlobalTheory_FunObj_exists_vol
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV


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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks}
variable (ch : Choice R)
namespace GlobalTheory.RowTest
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hch : R.IsChain) {sc : Consts} {G : GridData R.toLevCh sc} {W : G.Weil}
    (hW : W.Over R) (S : SumChoice W Set.univ) (cv : ChainVec R) :
    ∃ M rm rp n e, 0 < n ∧ M.IsRow ∧ rm.Over R ∧ ∀ ρ ξ c, Guard R → cv.w ≠ 0 →
      (∀ i j t, IsSquareConst W S.B rm t i j (c i j t)) → (⟨sc, G, W, M, ρ, ξ, cv, rm, S, rp, n, e, c⟩ : Choice R).IsBase := by
  obtain ⟨M, hM⟩ := exists_vol G hL A.μ0
  obtain ⟨rm, hrm⟩ := exists_match_over hL hch hW
  obtain ⟨n, e, -, -, hn, -⟩ := TestLatModel.exists_testLat (G := G) (node_isV G hL (X := .grid 0 0) ⟨Nat.zero_le _, Nat.zero_le _⟩).sd.1.fg default
  exact ⟨M, rm, default, n, e, hn, hM.isRow, hrm, fun _ _ _ h1 h2 h3 => ⟨h1, hW, hM.isRow, hrm, h2, h3⟩⟩
end GlobalTheory.RowTest
