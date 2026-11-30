-- Prove2me | solution 1 for GlobalTheory.TupleSumPos.tuple_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:32.796974+00:00
-- url     : https://prove2.me/submissions/cb6d7975-f763-41bc-8edb-ac4ca9d33dd5

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
import Definitions.hex_64.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormSqPullbackTensorEqProd
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNeZeroOnCoset
import Definitions.hex_f0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorsLattice
import Theorems.hex_e2.hex_54.Thm_GlobalTheory_TupleSumPos_act_add_vec
import Theorems.hex_be.hex_2c.Thm_GlobalTheory_TupleSumPos_act_smul_vec
import Theorems.hex_a8.hex_64.Thm_GlobalTheory_TupleSumPos_five_smul_mem
import Theorems.hex_16.hex_26.Thm_GlobalTheory_TupleSumPos_finite_torsion
import Theorems.hex_9f.hex_c9.Thm_GlobalTheory_TupleSumPos_exists_generators_period
import Theorems.hex_19.hex_7c.Thm_GlobalTheory_ThetaBound_l2_pos_of_mem_sec_of_ne_zero
import Theorems.hex_d9.hex_00.Thm_GlobalTheory_TorsionCoset_exists_ne_zero_on_coset
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_7d.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_I2_pointwiseNormSq_add_period
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.TupleSumPos
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace GlobalTheory.TupleSumPos
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : DataX E r) (x : Frame X.Ψ r) (A : TorusAt X.toData x), 0 < ∑ᶠ (a : Fin A.T.r → Vsp A.T.dim) (_ : a ∈ {a : Fin A.T.r → Vsp A.T.dim | (∀ j, a j ∈ ZSpan.fundamentalDomain A.T.b) ∧ (∀ j, ((5 : ℂ) ^ 2) • a j ∈ A.T.L) ∧ ∀ x ∈ A.T.L, ∃ c : Fin A.T.r → 𝓞 E, ∃ y ∈ A.T.L, x = ∑ j, act (c j) (((5 : ℂ) ^ 2) • a j) + (5 : ℂ) • y}), ∏ b, A.T.ptN2 1 A.s (fun _ => a b) / A.T.l2 1 A.s := by
  intro E _ _ _ r X x A
  set S := {a : Fin A.T.r → Vsp A.T.dim | (∀ j, a j ∈ ZSpan.fundamentalDomain A.T.b) ∧ (∀ j, ((5 : ℂ) ^ 2) • a j ∈ A.T.L) ∧ ∀ x ∈ A.T.L, ∃ c : Fin A.T.r → 𝓞 E, ∃ y ∈ A.T.L, x = ∑ j, act (c j) (((5 : ℂ) ^ 2) • a j) + (5 : ℂ) • y} with hS
  have hfin : S.Finite :=
    (Set.Finite.pi' fun _ : Fin A.T.r => finite_torsion A.T).subset fun a ha j => ⟨ha.1 j, ha.2.1 j⟩
  have hl : 0 < A.T.l2 1 A.s := GlobalTheory.ThetaBound.l2_pos_of_mem_sec_of_ne_zero A.T le_rfl A.s_mem A.s_ne
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨e, heL, he⟩ := exists_generators_period A
  choose y hyL hy using fun j =>
    GlobalTheory.TorsionCoset.exists_ne_zero_on_coset E A.T A.s A.s_mem A.s_ne 5 (by norm_num) (((5 : ℂ) ^ 2)⁻¹ • e j)
  simp only [Nat.cast_ofNat] at hy
  set w : Fin A.T.r → Vsp A.T.dim := fun j => ((5 : ℂ) ^ 2)⁻¹ • e j + (5 : ℂ)⁻¹ • y j with hw
  set z : Fin A.T.r → Vsp A.T.dim := fun j =>
    y j - (5 : ℂ) • (ZSpan.floor A.T.b (w j) : Vsp A.T.dim) with hz
  have hzL : ∀ j, z j ∈ A.T.L := fun j =>
    A.T.L.sub_mem (hyL j) (five_smul_mem A.T (ZSpan.floor A.T.b (w j)).2)
  have h25 : ∀ j, ((5 : ℂ) ^ 2) • ZSpan.fract A.T.b (w j) = e j + (5 : ℂ) • z j := fun j => by
    rw [ZSpan.fract_apply]
    simp only [hz]
    generalize (ZSpan.floor A.T.b (w j) : Vsp A.T.dim) = f
    simp only [hw]
    match_scalars <;> norm_num
  refine Finset.sum_pos' (fun a _ => Finset.prod_nonneg fun b _ => div_nonneg ?_ hl.le)
    ⟨fun j => ZSpan.fract A.T.b (w j), hfin.mem_toFinset.2 ⟨fun j => ?_, fun j => ?_, fun v hv => ?_⟩,
      Finset.prod_pos fun j _ => div_pos ?_ hl⟩
  · unfold PT.ptN2; positivity
  · exact ZSpan.fract_mem_fundamentalDomain _ _
  · rw [h25]; exact A.T.L.add_mem (heL j) (five_smul_mem A.T (hzL j))
  · obtain ⟨c, u, hu, h⟩ := he v hv
    refine ⟨c, u - ∑ j, act (c j) (z j),
      A.T.L.sub_mem hu (A.T.L.sum_mem fun j _ => A.T.stable _ _ (hzL j)), ?_⟩
    simp only [h25, act_add_vec, act_smul_vec, Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub]
    rw [h]; abel
  · have hp := pointwiseNormSq_add_period A.T A.s_mem
      (γ := fun _ => (ZSpan.floor A.T.b (w j) : Vsp A.T.dim))
      (fun _ => (ZSpan.floor A.T.b (w j)).2) (fun _ => ZSpan.fract A.T.b (w j))
    have e1 : ((fun _ : Fin 1 => ZSpan.fract A.T.b (w j)) +
        fun _ => (ZSpan.floor A.T.b (w j) : Vsp A.T.dim)) = fun _ => w j := by
      funext k; simp [ZSpan.fract_apply]
    rw [← hp, e1]
    unfold PT.ptN2
    exact mul_pos (pow_pos (norm_pos_iff.2 (hy j)) 2) (Real.exp_pos _)
end GlobalTheory.TupleSumPos
