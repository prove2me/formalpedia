-- Prove2me | solution 1 for Auto.sqfct_eq_sqFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:54:04.71483+00:00
-- url     : https://prove2.me/submissions/67bd8c35-7fdb-45b0-86d6-4ad65afd226d

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) :
    Superorthogonal.sqfct f = sqFun f := by
  funext x
  simp [Superorthogonal.sqfct, sqFun, tsum_fintype, Real.sqrt_eq_rpow, one_div]
end Auto
