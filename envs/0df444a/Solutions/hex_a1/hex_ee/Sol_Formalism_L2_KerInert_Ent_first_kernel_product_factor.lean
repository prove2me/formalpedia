-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.first_kernel_product_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:29:48.579809+00:00
-- url     : https://prove2.me/submissions/76ad6688-f629-4967-82ac-c60ed865815c

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_1e.hex_fd.Thm_Formalism_L2_KerInert_Ent_PhB_const
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_aa.hex_0c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_mul
import Theorems.hex_69.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_inParamK_mul
import Theorems.hex_cc.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expK_add
import Theorems.hex_52.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exp_neg_integral
import Theorems.hex_3b.hex_b2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_expK_sum
import Theorems.hex_0e.hex_e9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParamK_map
import Theorems.hex_06.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_const
import Theorems.hex_80.hex_e1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_eq
import Theorems.hex_eb.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_neg
import Theorems.hex_52.hex_17.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_lX_const
import Theorems.hex_0b.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_expK
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution (j : ℕ) {Th : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p]}
    (hK : ExtensionGeneratorCondition p ℂ_[p] (Formalism.L2.G.Pend.OcC p) be Th) :
    ∃ U1 : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p], IntR (Formalism.L2.G.Pend.OcC p) (inParamK p ℂ_[p] U1) ∧
      Th = (∏ v, FC X be j v) * U1 := by
  obtain ⟨Ph, U0, hTh, hU0, _, hbe, hPh⟩ := hK
  have hcz := charZero_K' p (K0 p)
  have hΨ : (∑ e : X.EA j, sub2 p be (MvPowerSeries.X (Sum.inl e)) (MvPowerSeries.X (Sum.inr e)) :
      MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p)) = ∑ v, PhB X be j v := by
    unfold PhB
    exact Fintype.sum_sigma _
  rw [hΨ] at hPh
  obtain ⟨hc0, h, hh0, hE⟩ := hPh
  have hE0 : E0 p (inParam p (Ph - ∑ v, PhB X be j v)) := ⟨th_inParam_const p hc0, h, hh0, hE⟩
  obtain ⟨w, hw⟩ := exp_neg_integral p hE0
  refine ⟨MvPowerSeries.map (algebraMap (K0 p) ℂ_[p]) (expS p (-(Ph - ∑ v, PhB X be j v))) * U0, ?_, ?_⟩
  · rw [en_inParamK_mul]
    refine en_IntR_mul ?_ hU0
    have e1 : inParam p (expS p (-(Ph - ∑ v, PhB X be j v))) = expK (inParam p (-(Ph - ∑ v, PhB X be j v))) := by
      unfold inParam
      exact th_subst_expK _ (fun i => by
        have := th_lX_const p (K0 p) i
        rwa [Algebra.algebraMap_self, PowerSeries.map_id] at this) (by rw [map_neg, hc0, neg_zero])
    rw [th_inParamK_map p (K0 p) ℂ_[p], ← th_inParam_eq, e1, th_inParam_neg, hw]
    intro n
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    show ‖Formalism.L2.G.Pend.k0ToC p (algebraMap (WW p) (K0 p) _)‖ ≤ 1
    rw [Formalism.L2.G.Pend.witt_fraction_to_Cp_algebraMap]
    exact Formalism.L2.G.Pend.norm_wToC_le p _
  · have e2 : -Ph = ∑ v, (-PhB X be j v) + -(Ph - ∑ v, PhB X be j v) := by
      rw [Finset.sum_neg_distrib]; ring
    have e3 : expS p (-Ph) = (∏ v, expS p (-PhB X be j v)) * expS p (-(Ph - ∑ v, PhB X be j v)) := by
      have a1 : expK (∑ v, (-PhB X be j v) + -(Ph - ∑ v, PhB X be j v)) =
          expK (∑ v, (-PhB X be j v)) * expK (-(Ph - ∑ v, PhB X be j v)) :=
        expK_add (by
          rw [map_sum]
          exact Finset.sum_eq_zero fun v _ => by rw [map_neg, PhB_const X be hbe, neg_zero])
          (by rw [map_neg, hc0, neg_zero])
      have a2 : expK (∑ v, (-PhB X be j v)) = ∏ v, expK (-PhB X be j v) :=
        th_expK_sum _ _ fun v _ => by rw [map_neg, PhB_const X be hbe, neg_zero]
      rw [e2]
      exact a1.trans (by rw [a2]; rfl)
    rw [hTh, e3, map_mul, map_prod, mul_assoc]
    rfl
end Formalism.L2.KerInert.Ent
