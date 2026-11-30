-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_proof_c089978d912b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:32:03.164436+00:00
-- url     : https://prove2.me/submissions/ebc521b4-0dc9-432b-a750-de1a234107df

import Mathlib
import Definitions.hex_72.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphMetric
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
import Theorems.hex_4d.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isOpen_allNZ_6c134746ddee
import Theorems.hex_a9.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldPart_mem_mcPts_badf83b340ea
import Theorems.hex_dc.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137
import Theorems.hex_e3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
theorem _root_.solution (hF : LiftGraphFactor.Statement) : LiftGraphMetric.Statement := by
  intro K _ _ ι _ Ω _ y N P0 a r v hP0 hN hNc hv hgen
  classical
  obtain ⟨Φ, hΦs, hΦp, hΦh, hΦc, hΦv, hΦl⟩ := hF K ι Ω y N a r v hv hgen
  let U : Set ((Σ k, addIdx ι r k) → ℂ) := {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
  let U0 : Set ((Σ k, ι k) → ℂ) := {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0}
  let S : ((Σ k, addIdx ι r k) → ℂ) → ℝ := fun z => ∑ i : Fin r, ‖z ⟨none, i⟩‖ ^ 2
  let F : ((Σ k, addIdx ι r k) → ℂ) → ℝ := fun z =>
    N.h (basePart₂ z) ^ a * Real.sqrt (S z) / Real.sqrt (Φ (basePart₂ z))
  have hUo : IsOpen U := isOpen_allNZ
  have hU0o : IsOpen U0 := isOpen_allNZ
  have hold : ∀ z ∈ U, basePart₂ z ∈ U0 := fun z hz k => hz (some k)
  have hSpos : ∀ z ∈ U, 0 < S z := by
    intro z hz
    obtain ⟨i, hi⟩ := hz none
    have hi' : 0 < ‖z ⟨none, i⟩‖ ^ 2 := by positivity
    exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun i : Fin r => ‖z ⟨none, i⟩‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  have hNpos : ∀ z ∈ U, 0 < N.h (basePart₂ z) := fun z hz => N.pos _ (hold z hz)
  have hΦpos : ∀ z ∈ U, 0 < Φ (basePart₂ z) := fun z hz => hΦp _ (hold z hz)
  have hFpos : ∀ z ∈ U, 0 < F z := fun z hz =>
    div_pos (mul_pos (pow_pos (hNpos z hz) _) (Real.sqrt_pos.2 (hSpos z hz))) (Real.sqrt_pos.2 (hΦpos z hz))
  have hmemU : ∀ c : Option K → ℂ, (∀ k, c k ≠ 0) → ∀ z : (Σ k, addIdx ι r k) → ℂ,
      ((fun p => c p.1 * z p) ∈ U ↔ z ∈ U) := by
    intro c hc z
    simp only [U, Set.mem_setOf_eq, ne_eq, mul_eq_zero, not_or]
    exact forall_congr' fun k => exists_congr fun i => and_iff_right (hc k)
  let A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (addIdx ι r) :=
    { a := unitDeg none
      h := fun z => if z ∈ U then F z else 0
      pos := fun z hz => by
        simp only [if_pos (show z ∈ U from hz)]
        exact hFpos z hz
      smul := by
        intro c z hc
        by_cases hz : z ∈ U
        · rw [if_pos ((hmemU c hc z).2 hz), if_pos hz]
          let c' : K → ℂ := fun k => c (some k)
          have hc' : ∀ k, c' k ≠ 0 := fun k => hc _
          have h1 : N.h (basePart₂ (fun p => c p.1 * z p)) = (∏ k, ‖c' k‖ ^ N.a k) * N.h (basePart₂ z) :=
            N.smul c' (basePart₂ z) hc'
          have h2 : Φ (basePart₂ (fun p => c p.1 * z p)) =
              (∏ k, ‖c' k‖ ^ ((a • N.a) k)) ^ 2 * Φ (basePart₂ z) :=
            hΦh c' (basePart₂ z) hc' (hold z hz)
          have h3 : S (fun p => c p.1 * z p) = ‖c none‖ ^ 2 * S z := by
            simp only [S, norm_mul, mul_pow, Finset.mul_sum]
          have hprod : ∏ k : Option K, ‖c k‖ ^ (unitDeg (none : Option K) k) = ‖c none‖ := by
            rw [Fintype.prod_option]
            simp [unitDeg]
          have hpow : (∏ k, ‖c' k‖ ^ N.a k) ^ a = ∏ k, ‖c' k‖ ^ ((a • N.a) k) := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
          have hPpos : 0 < ∏ k, ‖c' k‖ ^ ((a • N.a) k) :=
            Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 (hc' k)) _
          have hs1 : Real.sqrt (S (fun p => c p.1 * z p)) = ‖c none‖ * Real.sqrt (S z) := by
            rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hs2 : Real.sqrt (Φ (basePart₂ (fun p => c p.1 * z p))) =
              (∏ k, ‖c' k‖ ^ ((a • N.a) k)) * Real.sqrt (Φ (basePart₂ z)) := by
            rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hPpos.le]
          have hΦ0 : 0 < Real.sqrt (Φ (basePart₂ z)) := Real.sqrt_pos.2 (hΦpos z hz)
          simp only [F]
          rw [hprod, hs1, hs2, h1, mul_pow, hpow]
          field_simp
        · rw [if_neg (mt (hmemU c hc z).1 hz), if_neg hz, mul_zero] }
  have hAh : ∀ z, A.h z = if z ∈ U then F z else 0 := fun z => rfl
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hoR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, addIdx ι r k) → ℂ => basePart₂ z) :=
    ((oldCLM (ι := ι) r).restrictScalars ℝ).contDiff
  have hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ _)
  have hNs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N.h U0 := hN.1
  have hNo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => N.h (basePart₂ z)) U :=
    hNs.comp hoR.contDiffOn fun z hz => hold z hz
  have hΦo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => Φ (basePart₂ z)) U :=
    hΦs.comp hoR.contDiffOn fun z hz => hold z hz
  have hFs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U :=
    ((hNo.pow a).mul (hS.contDiffOn.sqrt fun z hz => (hSpos z hz).ne')).div
      (hΦo.sqrt fun z hz => (hΦpos z hz).ne') fun z hz => (Real.sqrt_pos.2 (hΦpos z hz)).ne'
  have hAs : IsSmoothHerm A := hFs.congr fun z hz => by rw [hAh, if_pos hz]
  refine ⟨A, rfl, ?_, ⟨hAs, ?_⟩, ?_⟩
  ·
    intro z
    have hmem : (fun p => (starRingEnd ℂ) (z p)) ∈ U ↔ z ∈ U := by
      simp only [U, Set.mem_setOf_eq, ne_eq, map_eq_zero]
    rw [hAh, hAh]
    by_cases hz : z ∈ U
    · rw [if_pos (hmem.2 hz), if_pos hz]
      have e1 : N.h (basePart₂ fun p => (starRingEnd ℂ) (z p)) = N.h (basePart₂ z) := hNc (basePart₂ z)
      have e2 : Φ (basePart₂ fun p => (starRingEnd ℂ) (z p)) = Φ (basePart₂ z) := hΦc (basePart₂ z)
      simp only [F, S]
      rw [e1, e2]
      simp only [Complex.norm_conj]
    · rw [if_neg (mt hmem.1 hz), if_neg hz]
  ·
    intro z hz ξ hξ
    have hzU : z ∈ U := hz.1
    have hw := oldPart_mem_mcPts hz
    have hwU : basePart₂ z ∈ U0 := hw.1
    have hev : (fun x => Real.log (A.h x)) =ᶠ[𝓝 z] fun x =>
        (a : ℝ) * Real.log (N.h (basePart₂ x)) +
          (1 / 2 : ℝ) * (Real.log (S x) + (-1 : ℝ) * Real.log (Φ (basePart₂ x))) := by
      filter_upwards [hUo.mem_nhds hzU] with x hx
      rw [hAh, if_pos hx]
      have hN0 := hNpos x hx
      have hS0 := hSpos x hx
      have hΦ0 := hΦpos x hx
      simp only [F]
      rw [Real.log_div (by positivity) (Real.sqrt_pos.2 hΦ0).ne', Real.log_mul (by positivity)
        (Real.sqrt_pos.2 hS0).ne', Real.log_pow, Real.log_sqrt hS0.le, Real.log_sqrt hΦ0.le]
      ring
    have hNlog : ContDiffAt ℝ 2 (fun w => Real.log (N.h w)) (basePart₂ z) :=
      ((hNs.contDiffAt (hU0o.mem_nhds hwU)).of_le h2le).log (N.pos _ hwU).ne'
    have hL1 : ContDiffAt ℝ 2 (fun x => Real.log (N.h (basePart₂ x))) z :=
      hNlog.comp z (hoR.contDiffAt.of_le h2le)
    have hL2 : ContDiffAt ℝ 2 (fun x => Real.log (S x)) z :=
      (hS.contDiffAt.of_le h2le).log (hSpos z hzU).ne'
    have hL3 : ContDiffAt ℝ 2 (fun x => Real.log (Φ (basePart₂ x))) z :=
      (((hΦs.contDiffAt (hU0o.mem_nhds hwU)).of_le h2le).log (hΦp _ hwU).ne').comp z
        (hoR.contDiffAt.of_le h2le)
    have hcomp : ReciprocityTheory.AnForm.levi (fun x => Real.log (N.h (basePart₂ x))) z ξ =
        ReciprocityTheory.AnForm.levi (fun w => Real.log (N.h w)) (basePart₂ z) (basePart₂ ξ) := by
      have h := ReciprocityTheory.AnForm.levi_comp (φ := fun w => Real.log (N.h w))
        (τ := ⇑(oldCLM (ι := ι) r)) (z := z) ξ ((oldCLM (ι := ι) r).analyticAt z) hNlog
      rw [ContinuousLinearMap.fderiv] at h
      exact h
    have hsemi : 0 ≤ ReciprocityTheory.AnForm.levi (fun w => Real.log (N.h w)) (basePart₂ z) (basePart₂ ξ) :=
      hN.2 (basePart₂ z) hw (basePart₂ ξ) (isConeTangent_oldPart hP0 hξ)
    have hfac : ReciprocityTheory.AnForm.levi (fun x => Real.log (Φ (basePart₂ x))) z ξ =
        ReciprocityTheory.AnForm.levi (fun x => Real.log (S x)) z ξ := hΦl z hz ξ hξ
    show 0 ≤ ReciprocityTheory.AnForm.levi (fun x => Real.log (A.h x)) z ξ
    rw [ReciprocityTheory.AnForm.levi_congr hev,
      ReciprocityTheory.AnForm.levi_add_smul (f := fun x => (a : ℝ) * Real.log (N.h (basePart₂ x)))
        (1 / 2 : ℝ) (contDiffAt_const.mul hL1) (hL2.add (contDiffAt_const.mul hL3)) ξ,
      levi_const_mul (a : ℝ) hL1 ξ,
      ReciprocityTheory.AnForm.levi_add_smul (-1 : ℝ) hL2 hL3 ξ, hcomp, hfac]
    have := mul_nonneg (Nat.cast_nonneg a) hsemi
    linarith
  ·
    intro z hz j
    have hzU : z ∈ U := hz.1
    have h := hΦv z hz j
    have hΦ0 : 0 < Real.sqrt (Φ (basePart₂ z)) := Real.sqrt_pos.2 (hΦpos z hzU)
    rw [hAh, if_pos hzU]
    simp only [F]
    rw [mul_div_assoc', ← mul_assoc, h, mul_div_assoc, div_self hΦ0.ne', mul_one]
end GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
