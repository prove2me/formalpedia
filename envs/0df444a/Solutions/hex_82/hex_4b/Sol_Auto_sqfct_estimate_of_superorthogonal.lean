-- Prove2me | solution 1 for Auto.sqfct_estimate_of_superorthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:02:39.870902+00:00
-- url     : https://prove2.me/submissions/cb9bd6ce-f947-42b3-a7b1-360c1c113a9e

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_7f.hex_3f.Thm_Auto_sqfct_eq_sqFun
public import Theorems.hex_39.hex_73.Thm_Auto_cdw_theorem_1_1
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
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
namespace Auto
theorem _root_.solution (μ : Measure α) {N : ℕ}
    {f : Fin N → α → ℂ} (hf : Superorthogonal.CDW.Superorthogonal μ f)
    (hf' : ∀ j, MemLp (f j) 4 μ) :
    eLpNorm (∑ j, f j) 4 μ ≤
      ENNReal.ofReal (33 * (1 + Real.log N) ^ 2) *
        eLpNorm (Superorthogonal.sqfct f) 4 μ := by
  have ho : OrderedSuperorthogonal μ f :=
    ⟨hf', fun i j k l hij hjk hkl ↦ (hf.superorthogonal i j k l hij hjk hkl).1,
      fun i j k l hij hjk hkl ↦ (hf.superorthogonal i j k l hij hjk hkl).2⟩
  have hsum : MemLp (∑ j, f j) 4 μ := by
    have heq : (∑ j, f j) = fun x ↦ ∑ j, f j x := by
      ext x
      simp
    rw [heq]
    exact memLp_finsetSum Finset.univ (fun j _ ↦ hf' j)
  have hleft : eLpNorm (∑ j, f j) 4 μ =
      ENNReal.ofReal (nrm4 μ (fun x ↦ ∑ j, f j x)) := by
    rw [hsum.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [nrm4, pow4, one_div]
  have hright : eLpNorm (Superorthogonal.sqfct f) 4 μ =
      ENNReal.ofReal (nrmS μ f) := by
    rw [sqfct_eq_sqFun,
      (memLp_sqFun hf').eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [nrmS, pow4S, Real.norm_of_nonneg (sqFun_nonneg f _),
      one_div]
  rw [hleft, hright, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (cdw_theorem_1_1 ho)
end Auto
