-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:03.324359+00:00
-- url     : https://prove2.me/submissions/617bb90b-cea3-44fe-9e42-5f1925d2ad15

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
import Theorems.hex_9d.hex_10.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce
import Theorems.hex_40.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9
import Theorems.hex_5c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
import Theorems.hex_92.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution [CompactSpace X] [T2Space X] (hYo : IsOpen Yo)
    (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    {CE : ℝ} (hCE : 0 ≤ CE) (hT : TailMassBound A Yo r (fun i => potForm th (u i)) CE) (R : ℝ) (hR : Real.exp 1 ≤ R) :
    ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal ((ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
      (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) ≤
      ENNReal.ofReal (shellConst D * CE * Real.log R ^ (D + 1) / R) := by
  have hRpos : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR
  have hL : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR
  have hk2 : ∀ k : ℕ, Real.exp 1 ≤ 2 ^ k * R := fun k =>
    hR.trans (le_mul_of_one_le_left hRpos.le (one_le_pow₀ one_le_two))
  have hS : ∀ k : ℕ, ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal ((ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
      (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) =
      ENNReal.ofReal (mInt A (fun i => potForm th (u i)) ((tail Yo r (2 ^ k * R)).indicator 1)) := fun k =>
    sum_lintegral_eq_mInt hYo hth hu hnn _ (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      (fun x hx => indicator_of_notMem (fun h => hx h.1) _) (hT _ (hk2 k)).1
  have hW : ∀ (k : ℕ) (i : Fin A.n), IntegrableOn (fun z => (ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
      (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z)
      (A.chart i).target := fun k i =>
    ReciprocityTheory.AnForm.M.integrableOn_weight A _ _ _ (hT _ (hk2 k)).1 i
  generalize (ReciprocityTheory.AnForm.M.existsPartition A).some = P at hS hW ⊢

  have hpt : ∀ i, ∀ z ∈ (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
      (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) ≤
      ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) * ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
        (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := by
    intro i z hz
    by_cases hx : (A.chart i).symm z ∈ tail Yo r R
    · obtain ⟨k, hk1, hk2'⟩ := shell_exists hR hx.2
      have hw : 0 ≤ P.χ i ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z :=
        mul_nonneg (P.nonneg i _) (locDens_nonneg_on hYo hth hu hnn i hz hx.1)
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [indicator_of_mem hx, indicator_of_mem (show (A.chart i).symm z ∈ tail Yo r (2 ^ k * R)
        from ⟨hx.1, hk1⟩), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Pi.one_apply, mul_one]
      calc P.χ i ((A.chart i).symm z) * Real.log (r ((A.chart i).symm z)) * locDens A (fun i => potForm th (u i)) i z
          = Real.log (r ((A.chart i).symm z)) * (P.χ i ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := by
            ring
        _ ≤ ((k : ℝ) + 2) * Real.log R * (P.χ i ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) :=
            mul_le_mul_of_nonneg_right hk2' hw
        _ = _ := by ring
    · rw [indicator_of_notMem hx]
      simp

  have hchart : ∀ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
      (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) ≤
      ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) * ∫⁻ z in (A.chart i).target,
        ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
          (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := by
    intro i
    calc _ ≤ ∫⁻ z in (A.chart i).target, ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) *
          ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
            (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (A.chart i).open_target.measurableSet
            (hpt i))
      _ = ∑' k : ℕ, ∫⁻ z in (A.chart i).target, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) *
          ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
            (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) :=
          lintegral_tsum fun k => ((hW k i).aemeasurable.ennreal_ofReal).const_mul _
      _ = _ := by
          congr 1
          funext k
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

  have hshell : ∀ k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) *
      ENNReal.ofReal (mInt A (fun i => potForm th (u i)) ((tail Yo r (2 ^ k * R)).indicator 1)) ≤
      ENNReal.ofReal (CE * Real.log R ^ (D + 1) / R * (((k : ℝ) + 2) ^ (D + 1) / 2 ^ k)) := by
    intro k
    have hc : 0 ≤ ((k : ℝ) + 2) * Real.log R := by positivity
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := (hT _ (hk2 k)).2
    have hlog0 : 0 ≤ Real.log (2 ^ k * R) := Real.log_nonneg (by
      have := hk2 k; linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlogk : Real.log (2 ^ k * R) ≤ ((k : ℝ) + 2) * Real.log R := by
      rw [Real.log_mul (by positivity) hRpos.ne', Real.log_pow]
      have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpow := pow_le_pow_left₀ hlog0 hlogk D
    have h2kR : 0 < 2 ^ k * R := by positivity
    calc ((k : ℝ) + 2) * Real.log R * mInt A (fun i => potForm th (u i)) ((tail Yo r (2 ^ k * R)).indicator 1)
        ≤ ((k : ℝ) + 2) * Real.log R * (CE * Real.log (2 ^ k * R) ^ D / (2 ^ k * R)) :=
          mul_le_mul_of_nonneg_left hm hc
      _ ≤ ((k : ℝ) + 2) * Real.log R * (CE * (((k : ℝ) + 2) * Real.log R) ^ D / (2 ^ k * R)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hCE) h2kR.le) hc
      _ = _ := by
          rw [mul_pow]
          field_simp
          ring

  calc ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
        (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z)
      ≤ ∑ i, ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) * ∫⁻ z in (A.chart i).target,
          ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
            (tail Yo r (2 ^ k * R)).indicator 1 ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) :=
        Finset.sum_le_sum fun i _ => hchart i
    _ = ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) * Real.log R) *
          ENNReal.ofReal (mInt A (fun i => potForm th (u i)) ((tail Yo r (2 ^ k * R)).indicator 1)) := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        funext k
        rw [← Finset.mul_sum, hS k]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (CE * Real.log R ^ (D + 1) / R *
          (((k : ℝ) + 2) ^ (D + 1) / 2 ^ k)) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (shellConst D * CE * Real.log R ^ (D + 1) / R) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_shell D).mul_left _), tsum_mul_left, shellConst]
        congr 1
        ring
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
