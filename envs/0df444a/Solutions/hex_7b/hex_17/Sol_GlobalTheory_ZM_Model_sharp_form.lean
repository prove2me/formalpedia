-- Prove2me | solution 1 for GlobalTheory.ZM.Model.sharp_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:42.386753+00:00
-- url     : https://prove2.me/submissions/033c0630-4e23-4e0c-aa66-a7bd8c440d52

import Mathlib
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Theorems.hex_ce.hex_b0.Thm_GlobalTheory_ZM_Model_dual_sum
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_e8_transpose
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
theorem _root_.solution (x x' : Fin (2 * (8 * h)) → ℤ) :
    ∑ u, ∑ v, E8 u v * omegaStd (sharpBas h x u) (sharpBas h x' v) =
      ∑ a : Fin (8 * h), (x (halves _ (.inl a)) * x' (halves _ (.inr a)) - x (halves _ (.inr a)) * x' (halves _ (.inl a))) := by
  have hs : ∀ u v, E8 u v = E8 v u := fun u v => congrFun (congrFun e8_transpose v) u
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have key : ∀ (A B : Fin 8 → Fin h → ℤ), ∑ u, ∑ v, ∑ i, E8 u v * (A u i * ∑ w, E8inv v w * B w i) = ∑ u, ∑ i, A u i * B u i := by
    intro A B
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← dual_sum (fun w => B w i) u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1 := key (fun u i => x (halves _ (.inl (finProdFinEquiv (u, i))))) (fun u i => x' (halves _ (.inr (finProdFinEquiv (u, i)))))
  have k2 := key (fun u i => x' (halves _ (.inl (finProdFinEquiv (u, i))))) (fun u i => x (halves _ (.inr (finProdFinEquiv (u, i)))))
  rw [Finset.sum_comm] at k2
  simp only [Finset.sum_sub_distrib]
  rw [← k1, show (∑ u, ∑ i, x (halves _ (.inr (finProdFinEquiv (u, i)))) * x' (halves _ (.inl (finProdFinEquiv (u, i))))) =
    ∑ u, ∑ i, x' (halves _ (.inl (finProdFinEquiv (u, i)))) * x (halves _ (.inr (finProdFinEquiv (u, i)))) from by
      simp only [mul_comm], ← k2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib, omegaStd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs v u]
  simp only [sharpBas, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  ring
end GlobalTheory.ZM.Model
