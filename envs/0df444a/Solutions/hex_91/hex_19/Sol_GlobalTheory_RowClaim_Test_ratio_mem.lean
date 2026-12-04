-- Prove2me | solution 1 for GlobalTheory.RowClaim.Test.ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:05:31.260923+00:00
-- url     : https://prove2.me/submissions/4057f213-cfc3-44f1-ad0f-7042358d408e

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Theorems.hex_09.hex_6e.Thm_GlobalTheory_RowClaim_Test_big_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_RowTest_ratio_eq_prod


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
namespace GlobalTheory.RowClaim.Test
theorem _root_.solution (h : RatioK) :
    Big fun {D} _ _ _ _ _ _ _ _ _ _ _ ch => ch.FieldOK → ∀ t, ratio ch t ∈ Set.range D.what₂.embLL := by
  refine big_mono h ?_
  rintro D Γ _ _ Pl0 T A Ks _ _ _ R ch - h hf t
  rw [ratio_eq_prod]
  exact D.what₂.embLL.fieldRange.prod_mem fun i _ => D.what₂.embLL.fieldRange.prod_mem fun j _ => h hf i j t
end GlobalTheory.RowClaim.Test
