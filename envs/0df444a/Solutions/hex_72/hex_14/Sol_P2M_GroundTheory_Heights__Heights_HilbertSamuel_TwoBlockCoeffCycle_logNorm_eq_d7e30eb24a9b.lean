-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:58.343651+00:00
-- url     : https://prove2.me/submissions/63280aee-fd7f-4fca-9a10-c8315fb457f1

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Theorems.hex_71.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_rel_mem_8b54387c667f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a1.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
import Theorems.hex_67.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_mul_4b5a37caea78
import Theorems.hex_56.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794
import Theorems.hex_56.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_zero_a2bc2a002176
import Theorems.hex_cb.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_matActC_one_cf3e2a16ed17
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]
variable {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
theorem _root_.solution {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {m m' : ConeMetric ℂ (Ix κ)} {c : κ}
    {l : Ix κ → ℤ} (hB : IsInvMat B) (hm' : ∀ z, m'.ρ (matActC B z) = m.ρ z)
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) {z : (Σ k, FinTwoTypeFamily κ k) → ℂ}
    (hz : z ∈ mcPts (twoBlockIdeal x (matAct B x))) :
    logNorm (blockLine m' 1) (twoBlockNum l) z = logNorm (blockLine m 0) (twoBlockDen c) z := by
  classical
  obtain ⟨d, hd, hN⟩ := ChangeOfLattice.exists_clear_den B
  choose N hN using hN
  set u : Ix κ → ℂ := fun p => z ⟨0, p.2⟩ with hu
  set w : Ix κ → ℂ := fun p => z ⟨1, p.2⟩ with hw
  set L : ℂ := ∑ i, (l i : ℂ) * w i with hL
  have hNΩ : ∀ j, ∑ k, ((N j k : ℤ) : Ω) * x k = ((d : ℤ) : Ω) * matAct B x j := fun j => by
    simp only [matAct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg (fun q : ℚ => (q : Ω)) (hN j k)
    push_cast at h
    rw [← h]
    push_cast
    ring
  have hNC : ∀ j, ∑ k, ((N j k : ℤ) : ℂ) * u k = (d : ℂ) * matActC B u j := fun j => by
    simp only [matActC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg (fun q : ℚ => (q : ℂ)) (hN j k)
    push_cast at h
    rw [← h]
    ring
  have key : ∀ j, z ⟨0, c⟩ * w j = L * matActC B u j := fun j => by
    have h0 := hz.2 _ (rel_mem hl (d : ℤ) (N j) j (hNΩ j))
    have h0' : (d : ℂ) * z ⟨0, c⟩ * w j - L * ∑ k, ((N j k : ℤ) : ℂ) * u k = 0 := by
      simpa [twoBlockNum, hL, hw, hu, map_sum] using h0
    rw [hNC j] at h0'
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    apply mul_left_cancel₀ hd'
    linear_combination h0'
  have hvec : z ⟨0, c⟩ • w = L • matActC B u := funext fun j => by simpa using key j
  have hnorm : ‖z ⟨0, c⟩‖ * m'.ρ w = ‖L‖ * m.ρ u := by
    rw [← m'.smul, hvec, m'.smul, hm']
  have hu0 : u ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hz.1 0
    exact hi (congrFun h0 ⟨(), i⟩)
  have hw0 : w ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hz.1 1
    exact hi (congrFun h0 ⟨(), i⟩)
  have hmu := m.pos u hu0
  have hmw := m'.pos w hw0
  have hnum : eval z (map (Int.castRingHom ℂ) (twoBlockNum l)) = L := by
    simp [twoBlockNum, hL, hw, map_sum]
  have hden : eval z (map (Int.castRingHom ℂ) (twoBlockDen c)) = z ⟨0, c⟩ := by
    simp [twoBlockDen]
  show Real.log (‖eval z (map (Int.castRingHom ℂ) (twoBlockNum l))‖ / m'.ρ w) =
    Real.log (‖eval z (map (Int.castRingHom ℂ) (twoBlockDen c))‖ / m.ρ u)
  rw [hnum, hden]
  by_cases hc0 : z ⟨0, c⟩ = 0
  · obtain ⟨B', -, hB'B⟩ := isInvMat_mul hB
    have hBu : matActC B u ≠ 0 := fun h0 => by
      apply hu0
      have h := congrArg (matActC B') h0
      rwa [ChangeOfLattice.matActC_mul, hB'B, MetricTransportSmooth.matActC_one, MetricTransportSmooth.matActC_zero] at h
    have hL0 : L = 0 := by
      have h : L • matActC B u = 0 := by rw [← hvec, hc0, zero_smul]
      exact (smul_eq_zero.mp h).resolve_right hBu
    simp [hc0, hL0]
  · congr 1
    rw [div_eq_div_iff hmw.ne' hmu.ne']
    linarith [hnorm]
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
