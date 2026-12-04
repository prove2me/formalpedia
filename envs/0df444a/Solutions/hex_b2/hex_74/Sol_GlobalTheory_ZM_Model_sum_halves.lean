-- Prove2me | solution 1 for GlobalTheory.ZM.Model.sum_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:05:25.864036+00:00
-- url     : https://prove2.me/submissions/f8942384-9c05-44b7-b884-b9785445b923

import Mathlib
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Theorems.hex_8a.hex_a0.Thm_GlobalTheory_ZM_Model_halves_inl
import Theorems.hex_68.hex_40.Thm_GlobalTheory_ZM_Model_halves_inr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
variable (h : ℕ)
namespace GlobalTheory.ZM.Model
theorem _root_.solution (g : ℕ) (i j : Fin (2 * g)) :
    ∑ a : Fin g, ((Pi.single i 1 : Fin (2 * g) → ℤ) (halves g (.inl a)) * (Pi.single j 1 : Fin (2 * g) → ℤ) (halves g (.inr a)) -
      (Pi.single i 1 : Fin (2 * g) → ℤ) (halves g (.inr a)) * (Pi.single j 1 : Fin (2 * g) → ℤ) (halves g (.inl a))) =
      Out.stdSymp g i j := by
  obtain ⟨i, rfl⟩ := (halves g).surjective i
  obtain ⟨j, rfl⟩ := (halves g).surjective j
  unfold Out.stdSymp
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Pi.single_apply, (halves g).injective.eq_iff, halves_inl, halves_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, if_false, mul_zero, zero_mul, sub_zero, zero_sub, ite_mul, one_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  all_goals
    try simp only [Fin.ext_iff]
    have := i.2
    have := j.2
    split_ifs <;> omega
end GlobalTheory.ZM.Model
