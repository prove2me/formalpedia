-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_proof_57b24cd7ba31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:47.955471+00:00
-- url     : https://prove2.me/submissions/5c321197-ca6d-4492-9369-557a01a6f789

import Mathlib
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphFactor
import Theorems.hex_94.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_isSmoothHerm_fsLineZ_dafea534e555
import Theorems.hex_da.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_conj_fsLineZ_9f4f99f7d816
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_4e.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917
import Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
import Theorems.hex_c7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
import Theorems.hex_76.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_secNormAt_eq_6a065535d6df
import Theorems.hex_54.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_4d.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isOpen_allNZ_6c134746ddee
import Theorems.hex_e3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
set_option linter.unusedSectionVars false
open LiftGraphFactor
namespace GroundTheory.Heights₂.Heights.Targets
namespace LiftGraphFactor
theorem _root_.solution (hExt : SectionNormSqExtension.Statement) : LiftGraphFactor.Statement := by
  intro K _ _ ι _ Ω _ y N a r v hv hgen
  classical
  let A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι := fsLineZ (a • N.a)
  have hA1 : ∀ j, v j ∈ chartLat y A.a 1 := hv
  have hgen' : KH.GeneratesOn y (fun k => ((1 : ℕ) : ℤ) * A.a k) v := by
    have e : (fun k => ((1 : ℕ) : ℤ) * A.a k) = a • N.a := by
      funext k
      simp [A, fsLineZ]
    rw [e]
    exact hgen
  obtain ⟨S, hSs, hSp, hSt, hSc, hSv, hSl⟩ :=
    hExt K ι Ω y A 1 r v (isSmoothHerm_fsLineZ _) (conj_fsLineZ _) hA1 hgen'
  let U0 : Set ((Σ k, ι k) → ℂ) := {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0}
  have hAs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A.h U0 := isSmoothHerm_fsLineZ _
  refine ⟨fun w => S w * A.h w ^ 2, hSs.mul (hAs.pow 2), fun w hw => mul_pos (hSp w hw) (pow_pos (A.pos w hw) 2),
    ?_, ?_, ?_, ?_⟩
  ·
    intro c w hc hw
    show S _ * A.h _ ^ 2 = _ * (S w * A.h w ^ 2)
    rw [hSt c w hc, A.smul c w hc]
    have hAa : A.a = a • N.a := rfl
    rw [hAa]
    ring
  ·
    intro w
    show S _ * A.h _ ^ 2 = S w * A.h w ^ 2
    rw [hSc w, conj_fsLineZ _ w]
  ·
    intro z hz j
    have hx := PowerBlockMetric.oldPart_mem hz
    obtain ⟨c, hc⟩ := PowerBlockMetric.graph_prop (A := A) (m := 1) hA1 hgen' hz
    have hvN : ∀ j, v j ∈ chartLat y N.a a := by
      intro j c' hc'
      have h := hv j c' hc'
      have e : ∀ k, -(((1 : ℕ) : ℤ) * (a • N.a) k) = -((a : ℤ) * N.a k) := fun k => by
        simp [Pi.smul_apply]
      simp only [e] at h
      exact h

    have key : ∀ j, secNormAt y N a (v j) (basePart₂ z) * N.h (basePart₂ z) ^ a =
        ‖PowerBlockMetric.val y A 1 (v j) (basePart₂ z)‖ * A.h (basePart₂ z) := by
      intro j
      obtain ⟨⟨g, h⟩, hr, hne⟩ := PowerBlockMetric.exists_rep_at (hA1 j) hx
      have hrN : PowerBlockMetric.IsRep y N.a a (v j) g h := by
        obtain ⟨dg, dh, hg, hh, hd, hy⟩ := hr
        refine ⟨dg, dh, hg, hh, fun k => ?_, hy⟩
        rw [hd k]
        simp [A, fsLineZ, Pi.smul_apply]
      have eA := PowerBlockMetric.val_spec (hA1 j) hx hr
      have eN := PowerBlockMetric.val_spec (hvN j) hx hrN
      have hNp : 0 < N.h (basePart₂ z) := N.pos _ hx.1
      have hAp : 0 < A.h (basePart₂ z) := A.pos _ hx.1
      have e2 : PowerBlockMetric.val y N a (v j) (basePart₂ z) * (N.h (basePart₂ z) : ℂ) ^ a =
          PowerBlockMetric.val y A 1 (v j) (basePart₂ z) * (A.h (basePart₂ z) : ℂ) := by
        apply mul_right_cancel₀ hne
        have := eN.symm.trans eA
        simp only [pow_one] at this
        linear_combination this
      rw [PowerBlockMetric.secNormAt_eq (hvN j) hx]
      have := congrArg norm e2
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hNp.le,
        Real.norm_of_nonneg hAp.le] at this
      exact this
    have hS : S (basePart₂ z) = ∑ i, ‖PowerBlockMetric.val y A 1 (v i) (basePart₂ z)‖ ^ 2 := by
      rw [hSv _ hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerBlockMetric.secNormAt_eq (hA1 i) hx]
    have hN : ∑ i : Fin r, ‖z ⟨none, i⟩‖ ^ 2 = ‖c‖ ^ 2 * S (basePart₂ z) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, norm_mul, mul_pow]
    have hSp' : 0 ≤ S (basePart₂ z) := (hSp _ hx.1).le
    have hAp : 0 < A.h (basePart₂ z) := A.pos _ hx.1
    rw [key j, hN, hc j, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul hSp', Real.sqrt_sq hAp.le, norm_mul]
    ring
  ·
    intro z hz ξ hξ
    have hx := PowerBlockMetric.oldPart_mem hz
    have hw : basePart₂ z ∈ U0 := hx.1
    have hU0o : IsOpen U0 := LiftGraphMetric.isOpen_allNZ
    have hUo : IsOpen {z : (Σ k, addIdx ι r k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := LiftGraphMetric.isOpen_allNZ
    have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
    have hoR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, addIdx ι r k) → ℂ => basePart₂ z) :=
      ((LiftGraphMetric.oldCLM (ι := ι) r).restrictScalars ℝ).contDiff
    have hSlog : ContDiffAt ℝ 2 (fun w => Real.log (S w)) (basePart₂ z) :=
      ((hSs.contDiffAt (hU0o.mem_nhds hw)).of_le h2le).log (hSp _ hw).ne'
    have hAlog : ContDiffAt ℝ 2 (fun w => Real.log (A.h w)) (basePart₂ z) :=
      ((hAs.contDiffAt (hU0o.mem_nhds hw)).of_le h2le).log (A.pos _ hw).ne'
    have hL1 : ContDiffAt ℝ 2 (fun x : (Σ k, addIdx ι r k) → ℂ => Real.log (∑ i : Fin r, ‖x ⟨none, i⟩‖ ^ 2)) z :=
      (PowerBlockMetric.contDiff_newSq.contDiffAt).log (PowerBlockMetric.newSq_pos hz.1).ne'
    have hL2 : ContDiffAt ℝ 2 (fun x : (Σ k, addIdx ι r k) → ℂ => Real.log (S (basePart₂ x))) z :=
      hSlog.comp z (hoR.contDiffAt.of_le h2le)
    have hL3 : ContDiffAt ℝ 2 (fun x : (Σ k, addIdx ι r k) → ℂ => Real.log (A.h (basePart₂ x))) z :=
      hAlog.comp z (hoR.contDiffAt.of_le h2le)
    have hcomp : ReciprocityTheory.AnForm.levi (fun x => Real.log (A.h (basePart₂ x))) z ξ =
        ReciprocityTheory.AnForm.levi (fun w => Real.log (A.h w)) (basePart₂ z) (basePart₂ ξ) := by
      have h := ReciprocityTheory.AnForm.levi_comp (φ := fun w => Real.log (A.h w))
        (τ := ⇑(LiftGraphMetric.oldCLM (ι := ι) r)) (z := z) ξ
        ((LiftGraphMetric.oldCLM (ι := ι) r).analyticAt z) hAlog
      rw [ContinuousLinearMap.fderiv] at h
      exact h
    have hev : (fun x : (Σ k, addIdx ι r k) → ℂ => Real.log (S (basePart₂ x) * A.h (basePart₂ x) ^ 2)) =ᶠ[𝓝 z]
        fun x => Real.log (S (basePart₂ x)) + (2 : ℝ) * Real.log (A.h (basePart₂ x)) := by
      filter_upwards [hUo.mem_nhds hz.1] with x hx'
      have hw' : basePart₂ x ∈ U0 := fun k => hx' (some k)
      rw [Real.log_mul (hSp _ hw').ne' (pow_pos (A.pos _ hw') 2).ne', Real.log_pow]
      norm_num
    have hgraph := hSl z hz ξ hξ
    have hsplit : (fun z' : (Σ k, addIdx ι r k) → ℂ =>
        Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2 - Real.log (S (basePart₂ z')) / 2) =
        fun z' => (1 / 2 : ℝ) * Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) +
          (-1 / 2 : ℝ) * Real.log (S (basePart₂ z')) := by
      funext z'
      ring
    show ReciprocityTheory.AnForm.levi _ z ξ = ReciprocityTheory.AnForm.levi _ z ξ
    change ReciprocityTheory.AnForm.levi _ z ξ = (1 : ℕ) * ReciprocityTheory.AnForm.levi _ (basePart₂ z) (basePart₂ ξ) at hgraph
    rw [hsplit, ReciprocityTheory.AnForm.levi_add_smul (f := fun x : (Σ k, addIdx ι r k) → ℂ =>
        (1 / 2 : ℝ) * Real.log (∑ j, ‖x ⟨none, j⟩‖ ^ 2)) (-1 / 2 : ℝ) (contDiffAt_const.mul hL1) hL2 ξ,
      ] at hgraph
    have hhalf := LiftGraphMetric.levi_const_mul (1 / 2 : ℝ) hL1 ξ
    erw [hhalf] at hgraph
    rw [← hcomp] at hgraph
    rw [ReciprocityTheory.AnForm.levi_congr hev, ReciprocityTheory.AnForm.levi_add_smul (2 : ℝ) hL2 hL3 ξ]
    push_cast at hgraph
    linarith
end LiftGraphFactor
end GroundTheory.Heights₂.Heights.Targets
