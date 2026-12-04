-- Prove2me | solution 1 for GlobalTheory.RowTest.psiN_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:30:26.102481+00:00
-- url     : https://prove2.me/submissions/af60c3b6-d1c5-473e-9ffb-842b2275f7e5

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero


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
theorem _root_.solution (h : cTot ch A.μ0 ≠ 0) (κ : ℂˣ) (z v : ℂ) (t : T) (a : Fin ch.n) (u : R.HE.H) :
    psiN ch κ a u = (z * ratio ch t)⁻¹ * v ↔ psiK ch a u = (z * cTot ch t)⁻¹ * κ * v := by
  have e : (z * ratio ch t)⁻¹ * v = cTot ch A.μ0 * ((κ⁻¹ : ℂˣ) : ℂ) * ((z * cTot ch t)⁻¹ * κ * v) := by
    have := κ.ne_zero
    rw [ratio, Units.val_inv_eq_inv_val, mul_inv, mul_inv, inv_div, div_eq_mul_inv]
    field_simp
  rw [e, psiN, mul_right_inj' (mul_ne_zero h (Units.ne_zero _))]
end GlobalTheory.RowTest
