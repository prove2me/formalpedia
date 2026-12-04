-- Prove2me | solution 1 for GlobalTheory.RowClaim.Test.formulaAt_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:40.948625+00:00
-- url     : https://prove2.me/submissions/eb35e870-2caf-4e74-9ac7-9674c8bcb681

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Theorems.hex_67.hex_27.Thm_GlobalTheory_RowClaim_Test_formulaAt_zero_iff
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_RowTest_psiK_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.Test
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A} {large₂ : SizeData₂ D}
variable {ch : Choice R} {κ κ' : ℂ} {ze ze' : T → D.what₂.LL}
set_option maxHeartbeats 1600000
namespace GlobalTheory.RowClaim.Test
theorem _root_.solution [Subsingleton R.HE.H] (ch : Choice R) : FormulaAt ch 0 fun _ => 1 :=
  formulaAt_zero_iff.2 fun t x _ a => by rw [Subsingleton.elim (R.Th t _) 0, psiK_zero, mul_zero]
end GlobalTheory.RowClaim.Test
