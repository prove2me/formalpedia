-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:47.810447+00:00
-- url     : https://prove2.me/submissions/b4cb3b55-2156-4f1c-98fd-bfeadf0b195d

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Theorems.hex_14.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644
import Theorems.hex_fa.hex_79.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_const_mul_9343a169a8aa
import Theorems.hex_83.hex_47.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_zero_4bb831af44e3
import Theorems.hex_cf.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_zero_c06f5e0ea9e1
import Theorems.hex_43.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1
import Theorems.hex_d9.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_f6.hex_3f.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace SystemIndependence
theorem _root_.solution (hN : DivisorNull.Statement) (hE : ProductBounds.Statement)
    {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (R R' : RegChartData A) (S : System R) (S' : System R') (g : X → ℝ) (B : ℝ)
    (hYo : R'.Yo = R.Yo) (hg : A.Smooth g) (hφ : ∀ x ∈ R.Yo, R.φ x = R'.φ x + g x)
    (hr : ∀ x ∈ R.Yo, |R.r x - R'.r x| ≤ B) (Om : KaehlerForm A) (C₁ : ℝ)
    (th : ℝ → Fin D → LocPot X) (u : ℝ → Fin D → X → ℝ)
    (hT : ∀ t, 0 < t → ∀ i, IsSmoothPotForm A R.Yo R.r Om C₁ (th t i) (u t i)) :
    ∃ V CE K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → S.ell₀ ≤ ell t → S'.ell₀ ≤ ell t → 1 ≤ ell t →
      Real.exp 1 + B ≤ ell t →
      |mInt A (fun i => potForm (th t i) (u t i)) (fun x => S.ph t x - S'.ph t x - g x)| ≤
        (2 * t ^ (1 / 3 : ℝ) + errE |S.C| t + errE |S'.C| t) * V +
          K * (CE * Real.log (ell t - B) ^ (D + 1) / (ell t - B)) := by
  obtain ⟨V, CE, hVC⟩ := hE A R Om C₁
  obtain ⟨hAn, hint⟩ := hN A R
  have hlogB : 0 ≤ Real.log (1 + |B|) := Real.log_nonneg (by linarith [abs_nonneg B])
  set K := |S.C| + |R.C| + |S'.C| + |R'.C| * (1 + Real.log (1 + |B|)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨V, CE, K, hK0, fun t ht h1 h2 h3 h4 => ?_⟩
  set ε := 2 * t ^ (1 / 3 : ℝ) + errE |S.C| t + errE |S'.C| t with hε
  set R₀ := ell t - B with hR₀
  have hR₀e : Real.exp 1 ≤ R₀ := by linarith
  obtain ⟨⟨hMi, hMeq, hMle⟩, hTl⟩ := hVC (th t) (u t) (hT t ht)
  obtain ⟨hTi, hTle⟩ := hTl R₀ hR₀e
  have hpot : ∀ i, IsPotential A (potForm (th t i) (u t i)) := fun i =>
    ReciprocityTheory.AnForm.M.isPotentialAdd A _ _ (hT t ht i).1.th_pot
      (ReciprocityTheory.AnForm.M.isPotential_ofFun A _ (hT t ht i).2)
  have hnn : ∀ i, FormNonneg A R.Yo (potForm (th t i) (u t i)) := fun i => (hT t ht i).1.nonneg
  have hcont : Continuous fun x => S.ph t x - S'.ph t x - g x :=
    ((ReciprocityTheory.AnForm.M.PLAux.smooth_continuous (S.smooth t ht h1)).sub
      (ReciprocityTheory.AnForm.M.PLAux.smooth_continuous (S'.smooth t ht h2))).sub
      (ReciprocityTheory.AnForm.M.PLAux.smooth_continuous hg)
  have hhI := ReciprocityTheory.AnForm.M.mIntegrableCont A _ hpot _ hcont

  have hL : 0 ≤ Real.log (ell t) / ell t := div_nonneg (Real.log_nonneg h3) (by linarith)
  have herr : ∀ c : ℝ, errE c t ≤ errE |c| t ∧ 0 ≤ errE |c| t := fun c => by
    unfold errE
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (le_abs_self c) hL, mul_nonneg (abs_nonneg c) hL⟩
  have ht3 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht.le _
  have hε0 : 0 ≤ ε := by linarith [(herr S.C).2, (herr S'.C).2]

  have hpt : ∀ x ∈ R.Yo, |S.ph t x - S'.ph t x - g x| ≤
      ε * R.Yo.indicator 1 x + K * (tail R.Yo R.r R₀).indicator (fun x => Real.log (R.r x)) x := by
    intro x hx
    have hx' : x ∈ R'.Yo := hYo ▸ hx
    have ha0 := S.le_ph t ht h1 x hx
    have hb0 := S'.le_ph t ht h2 x hx'
    have hrx := abs_le.mp (hr x hx)
    have hr1 := R.one_le_r x hx
    have hr1' := R'.one_le_r x hx'
    have heq : S.ph t x - S'.ph t x - g x = (S.ph t x - R.φ x) - (S'.ph t x - R'.φ x) := by
      rw [hφ x hx]; ring
    rw [heq, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have hab : |(S.ph t x - R.φ x) - (S'.ph t x - R'.φ x)| ≤
        (S.ph t x - R.φ x) + (S'.ph t x - R'.φ x) := by
      rw [abs_le]; constructor <;> linarith
    have htl0 : 0 ≤ K * (tail R.Yo R.r R₀).indicator (fun x => Real.log (R.r x)) x :=
      mul_nonneg hK0 (Set.indicator_nonneg (fun y hy => Real.log_nonneg (R.one_le_r y hy.1)) x)
    by_cases hfar : R₀ ≤ R.r x
    · rw [Set.indicator_of_mem (show x ∈ tail R.Yo R.r R₀ from ⟨hx, hfar⟩)]
      have hlr : 1 ≤ Real.log (R.r x) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith
      have hr' : R'.r x ≤ R.r x * (1 + |B|) := by
        nlinarith [le_abs_self B, abs_nonneg B]
      have hlog' : Real.log (R'.r x) ≤ Real.log (R.r x) + Real.log (1 + |B|) := by
        rw [← Real.log_mul (by linarith) (by linarith [abs_nonneg B])]
        exact Real.log_le_log (by linarith) hr'
      have hlog'0 : 0 ≤ Real.log (R'.r x) := Real.log_nonneg hr1'
      have ha : S.ph t x - R.φ x ≤ (|S.C| + |R.C|) * Real.log (R.r x) := by
        have e1 := S.ph_le t ht h1 x
        have e2 := R.le_φ x hx
        have e3 : R.C * Real.log (R.r x) ≤ |R.C| * Real.log (R.r x) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
        have e4 : |S.C| ≤ |S.C| * Real.log (R.r x) := le_mul_of_one_le_right (abs_nonneg _) hlr
        linarith [le_abs_self S.C]
      have hb : S'.ph t x - R'.φ x ≤
          (|S'.C| + |R'.C| * (1 + Real.log (1 + |B|))) * Real.log (R.r x) := by
        have e1 := S'.ph_le t ht h2 x
        have e2 := R'.le_φ x hx'
        have e3 : R'.C * Real.log (R'.r x) ≤ |R'.C| * Real.log (R'.r x) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlog'0
        have e4 : |R'.C| * Real.log (R'.r x) ≤
            |R'.C| * (Real.log (R.r x) + Real.log (1 + |B|)) :=
          mul_le_mul_of_nonneg_left hlog' (abs_nonneg _)
        have e5 : Real.log (1 + |B|) ≤ Real.log (1 + |B|) * Real.log (R.r x) :=
          le_mul_of_one_le_right hlogB hlr
        have e6 : |R'.C| * Real.log (1 + |B|) ≤ |R'.C| * (Real.log (1 + |B|) * Real.log (R.r x)) :=
          mul_le_mul_of_nonneg_left e5 (abs_nonneg _)
        have e7 : |S'.C| ≤ |S'.C| * Real.log (R.r x) := le_mul_of_one_le_right (abs_nonneg _) hlr
        nlinarith [le_abs_self S'.C]
      have hsum : (|S.C| + |R.C|) * Real.log (R.r x) +
          (|S'.C| + |R'.C| * (1 + Real.log (1 + |B|))) * Real.log (R.r x) = K * Real.log (R.r x) := by
        rw [hK]; ring
      linarith
    · have hnear : R.r x ≤ ell t := by linarith
      have hnear' : R'.r x ≤ ell t := by linarith
      have ha := S.near t ht h1 x hx hnear
      have hb := S'.near t ht h2 x hx' hnear'
      linarith [(herr S.C).1, (herr S'.C).1]

  have hbI : MIntegrable A (fun i => potForm (th t i) (u t i)) (fun x => ε * R.Yo.indicator 1 x +
      K * (tail R.Yo R.r R₀).indicator (fun x => Real.log (R.r x)) x) :=
    mIntegrable_linComb A _ ε hMi (mIntegrable_const_mul A _ K hTi)
  have hmain := abs_mInt_le A R.Yo _ hpot hnn hAn hint hhI hbI hpt
  have l1 := ReciprocityTheory.AnForm.M.mIntLinear A _ hpot ε (R.Yo.indicator 1)
    (fun x => K * (tail R.Yo R.r R₀).indicator (fun x => Real.log (R.r x)) x) hMi
    (mIntegrable_const_mul A _ K hTi)
  have l2 := ReciprocityTheory.AnForm.M.mIntLinear A _ hpot K
    ((tail R.Yo R.r R₀).indicator (fun x => Real.log (R.r x))) (fun _ => 0) hTi
    (mIntegrable_zero A _)
  simp only [add_zero, mInt_zero] at l2
  have hm0 : 0 ≤ mInt A (fun i => potForm (th t i) (u t i)) (R.Yo.indicator 1) :=
    mInt_nonneg_on A R.Yo _ hpot hnn _
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      (fun x hx => Set.indicator_of_notMem hx _)
  have hmV : mInt A (fun i => potForm (th t i) (u t i)) (R.Yo.indicator 1) ≤ V := hMeq.trans_le hMle
  have step1 := mul_le_mul_of_nonneg_left hmV hε0
  have step2 := mul_le_mul_of_nonneg_left hTle hK0
  rw [l1, l2] at hmain
  linarith
end SystemIndependence
end GroundTheory.Heights₂.Heights.AnalyticLimit
