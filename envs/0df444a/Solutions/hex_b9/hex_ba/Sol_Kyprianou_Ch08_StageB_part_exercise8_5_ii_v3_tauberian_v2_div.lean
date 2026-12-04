-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T19:27:57.961393+00:00
-- url     : https://prove2.me/submissions/97c68262-75d6-4f3e-a515-5d2c0f6b9481

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((2 * β) ^ 2 * G (2 * β) - (2 * β) * f 0)
      - 4 * Real.exp (-4) * (β ^ 2 * G β - β * f 0)) atTop atTop →
  Kyprianou.Ch08.HasExtendedRightSlope f ⊤ := by
  intro f β₀ G hf _hcont hmono hLap hdiv
  have hg_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f x - f 0 := by
    intro x hx
    have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
    linarith
  have hexpint : ∀ β : ℝ, 0 < β →
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) = 1 / β := by
    intro β hβ
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hβ
    rw [mul_zero, integral_exp_neg_Ioi_zero] at h
    have hform : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x))
        = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(β * x)) := by
      congr 1
      funext x
      congr 1
      ring
    rw [hform, h]
    simp [one_div]
  have hginteg : ∀ β : ℝ, max β₀ 0 < β →
      IntegrableOn (fun x => Real.exp (-β * x) * (f x - f 0)) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume)
        = G β - f 0 / β := by
    intro β hβ
    have hβ0 : β₀ < β := lt_of_le_of_lt (le_max_left β₀ 0) hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβ
    obtain ⟨hIntf, hIntval⟩ := hLap β hβ0
    have hIntC : IntegrableOn (fun x => f 0 * Real.exp (-β * x)) (Set.Ioi (0 : ℝ)) volume :=
      (exp_neg_integrableOn_Ioi 0 hβpos).const_mul (f 0)
    have hfun : (fun x => Real.exp (-β * x) * (f x - f 0))
        = (fun x => Real.exp (-β * x) * f x) - (fun x => f 0 * Real.exp (-β * x)) := by
      funext x
      simp [Pi.sub_apply]
      ring
    constructor
    · rw [hfun]
      exact hIntf.sub hIntC
    · have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume
          = ∫ x in Set.Ioi (0 : ℝ),
            (Real.exp (-β * x) * f x - f 0 * Real.exp (-β * x)) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
      rw [hval, integral_sub hIntf hIntC, hIntval, integral_const_mul,
        hexpint β hβpos, mul_one_div]
  -- the key comparison: slope(4/β) ≥ (Φ(2β) − 4e^{−4}Φ(β)) / 64
  have hkey : ∀ β : ℝ, max β₀ 1 < β →
      ((2 * β) ^ 2 * G (2 * β) - (2 * β) * f 0)
        - 4 * Real.exp (-4) * (β ^ 2 * G β - β * f 0)
      ≤ 64 * ((f (4 / β) - f 0) / (4 / β)) := by
    intro β hβ
    have hβpos : (0 : ℝ) < β :=
      lt_of_le_of_lt (zero_le_one.trans (le_max_right β₀ 1)) hβ
    have hβm : max β₀ 0 < β := lt_of_le_of_lt (max_le_max le_rfl zero_le_one) hβ
    have hβm2 : max β₀ 0 < 2 * β := lt_trans hβm (by linarith)
    obtain ⟨hgβ, hgβval⟩ := hginteg β hβm
    obtain ⟨hg2β, hg2βval⟩ := hginteg (2 * β) hβm2
    have h4β : (0 : ℝ) < 4 / β := by positivity
    -- split the 2β-integral at 4/β
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (4 / β) ∪ Set.Ioi (4 / β) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
      constructor
      · intro hx
        rcases lt_or_ge (4 / β) x with h | h
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
      · rintro (⟨hx, -⟩ | hx)
        · exact hx
        · exact lt_trans h4β hx
    have hdisj : Disjoint (Set.Ioc 0 (4 / β)) (Set.Ioi (4 / β)) :=
      Set.disjoint_left.2 (fun x hx1 hx2 => not_le.2 hx2 hx1.2)
    have hIntIoc2 : IntegrableOn (fun x => Real.exp (-(2 * β) * x) * (f x - f 0))
        (Set.Ioc 0 (4 / β)) volume :=
      hg2β.mono_set (fun x hx => hx.1)
    have hIntIoi2 : IntegrableOn (fun x => Real.exp (-(2 * β) * x) * (f x - f 0))
        (Set.Ioi (4 / β)) volume :=
      hg2β.mono_set (Set.Ioi_subset_Ioi h4β.le)
    have hsplit2 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
        = (∫ x in Set.Ioc 0 (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
          + ∫ x in Set.Ioi (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume := by
      rw [hunion]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIntIoc2 hIntIoi2
    -- window bound
    have hwin : (∫ x in Set.Ioc 0 (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
        ≤ (f (4 / β) - f 0) * (4 / β) := by
      have hle : (∫ x in Set.Ioc 0 (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
          ≤ ∫ x in Set.Ioc 0 (4 / β), (f (4 / β) - f 0) ∂volume := by
        refine MeasureTheory.setIntegral_mono_on hIntIoc2 ?_ measurableSet_Ioc (fun x hx => ?_)
        · exact integrableOn_const (hs := by
            rw [Real.volume_Ioc]
            exact ENNReal.ofReal_ne_top)
        · have hx0 : (0 : ℝ) ≤ x := hx.1.le
          have hgx : 0 ≤ f x - f 0 := hg_nonneg x (Set.mem_Ici.2 hx0)
          have hexp1 : Real.exp (-(2 * β) * x) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have h1 : (0 : ℝ) ≤ (2 * β) * x := mul_nonneg (by linarith) hx0
            have h2 : -(2 * β) * x = -((2 * β) * x) := by ring
            rw [h2]
            linarith
          have hmono' : f x - f 0 ≤ f (4 / β) - f 0 := by
            have h := hmono (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 h4β.le) hx.2
            linarith
          calc Real.exp (-(2 * β) * x) * (f x - f 0)
              ≤ 1 * (f x - f 0) := mul_le_mul_of_nonneg_right hexp1 hgx
            _ = f x - f 0 := one_mul _
            _ ≤ f (4 / β) - f 0 := hmono'
      refine le_trans hle ?_
      rw [MeasureTheory.setIntegral_const]
      have e : volume.real (Set.Ioc 0 (4 / β)) = 4 / β := by
        show (volume (Set.Ioc 0 (4 / β))).toReal = 4 / β
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h4β.le]
      rw [e, smul_eq_mul, mul_comm]
    -- tail bound
    have htail : (∫ x in Set.Ioi (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
        ≤ Real.exp (-4) * (G β - f 0 / β) := by
      have hIntIoiβ : IntegrableOn (fun x => Real.exp (-β * x) * (f x - f 0))
          (Set.Ioi (4 / β)) volume :=
        hgβ.mono_set (Set.Ioi_subset_Ioi h4β.le)
      have hstep1 : (∫ x in Set.Ioi (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
          ≤ ∫ x in Set.Ioi (4 / β),
              Real.exp (-4) * (Real.exp (-β * x) * (f x - f 0)) ∂volume := by
        refine MeasureTheory.setIntegral_mono_on hIntIoi2
          (hIntIoiβ.const_mul (Real.exp (-4))) measurableSet_Ioi (fun x hx => ?_)
        have hx4 : (4 : ℝ) ≤ β * x := by
          have h1 : β * (4 / β) ≤ β * x :=
            mul_le_mul_of_nonneg_left hx.le hβpos.le
          rwa [mul_div_cancel₀ 4 hβpos.ne'] at h1
        have hgx : 0 ≤ f x - f 0 := hg_nonneg x (Set.mem_Ici.2 (le_trans h4β.le hx.le))
        have hfact : Real.exp (-(2 * β) * x) * (f x - f 0)
            = (Real.exp (-β * x) * (f x - f 0)) * Real.exp (-β * x) := by
          have e1 : Real.exp (-(2 * β) * x)
              = Real.exp (-β * x) * Real.exp (-β * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [e1]
          ring
        rw [hfact]
        have h2 : (Real.exp (-β * x) * (f x - f 0)) * Real.exp (-β * x)
            ≤ (Real.exp (-β * x) * (f x - f 0)) * Real.exp (-4) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by linarith : -β * x ≤ -4))
            (mul_nonneg (Real.exp_nonneg _) hgx)
        linarith [h2]
      refine le_trans hstep1 ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      refine le_trans (MeasureTheory.setIntegral_mono_set hgβ ?_ ?_) (le_of_eq hgβval)
      · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
          mul_nonneg (Real.exp_nonneg _) (hg_nonneg x (Set.mem_Ici.2 hx.le)))
      · exact Filter.Eventually.of_forall (fun x (hx : x ∈ Set.Ioi (4 / β)) =>
          Set.mem_Ioi.2 (lt_trans h4β hx))
    -- assemble
    have hΦ2 : (2 * β) ^ 2 * G (2 * β) - (2 * β) * f 0
        = (2 * β) ^ 2 * (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume) := by
      rw [hg2βval]
      field_simp [show (2 : ℝ) * β ≠ 0 by positivity]
    have hΦ1 : β ^ 2 * G β - β * f 0
        = β ^ 2 * (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-β * x) * (f x - f 0) ∂volume) := by
      rw [hgβval]
      field_simp [hβpos.ne']
    rw [hΦ2, hΦ1, hsplit2]
    have hmul : (2 * β) ^ 2 * ((∫ x in Set.Ioc 0 (4 / β),
          Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
        + ∫ x in Set.Ioi (4 / β), Real.exp (-(2 * β) * x) * (f x - f 0) ∂volume)
        - 4 * Real.exp (-4) * (β ^ 2 * (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-β * x) * (f x - f 0) ∂volume))
      ≤ (2 * β) ^ 2 * ((f (4 / β) - f 0) * (4 / β))
        + 4 * Real.exp (-4) * (β ^ 2 * (G β - f 0 / β))
        - 4 * Real.exp (-4) * (β ^ 2 * (G β - f 0 / β)) := by
      rw [hgβval]
      have hA : (0:ℝ) ≤ (2 * β) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwin hA
      have h2 := mul_le_mul_of_nonneg_left htail hA
      linarith [h1, h2]
    refine le_trans hmul ?_
    have hfin : (2 * β) ^ 2 * ((f (4 / β) - f 0) * (4 / β))
        = 64 * ((f (4 / β) - f 0) / (4 / β)) := by
      field_simp [hβpos.ne']
      ring
    rw [hfin]
    linarith
  -- conclusion
  have hslope : Tendsto (fun h : ℝ => (f h - f 0) / h)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine tendsto_atTop.2 (fun C => ?_)
    obtain ⟨B, hB⟩ := eventually_atTop.1 (tendsto_atTop.1 hdiv (64 * C))
    set M : ℝ := max (max B (max β₀ 1 + 1)) 1 with hMdef
    have hM1 : max β₀ 1 + 1 ≤ M := le_max_of_le_left (le_max_right _ _)
    have hMB : B ≤ M := le_max_of_le_left (le_max_left _ _)
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hB' : ∀ β : ℝ, M ≤ β → C ≤ (f (4 / β) - f 0) / (4 / β) := by
      intro β hβ
      have hkey' := hkey β (lt_of_lt_of_le (lt_add_one _) (le_trans hM1 hβ))
      have hdiv' := hB β (le_trans hMB hβ)
      linarith [hkey', hdiv']
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨4 / M, div_pos (by norm_num) hMpos, fun h hdist hhIoi => ?_⟩
    have hh0 : (0 : ℝ) < h := hhIoi
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
    have hβge : M ≤ 4 / h := by
      rw [le_div_iff₀ hh0]
      rw [lt_div_iff₀ hMpos] at hdist
      linarith [hdist]
    have h3 := hB' (4 / h) hβge
    have hrw : 4 / (4 / h) = h := by field_simp [hh0.ne']
    rwa [hrw] at h3
  exact EReal.tendsto_coe_atTop.comp hslope
