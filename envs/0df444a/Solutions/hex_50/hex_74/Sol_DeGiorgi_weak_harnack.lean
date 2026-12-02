-- Prove2me | solution 1 for DeGiorgi.weak_harnack
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:37.252154+00:00
-- url     : https://prove2.me/submissions/1de9c943-7543-4e84-8a85-f35012bfada9

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
import Theorems.hex_46.hex_12.Thm_P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
import Theorems.hex_72.hex_4f.Thm_P2M_DeGiorgi_p__pos_1900205517b1
import Theorems.hex_63.hex_3f.Thm_DeGiorgi_weak_harnack_chain
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_9e.hex_0a.Thm_DeGiorgi_le_essInf_real_of_ae_le
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_ce.hex_82.Thm_DeGiorgi_one_le_C_weakHarnack0
import Theorems.hex_b9.hex_5f.Thm_DeGiorgi_one_le_C_weakHarnack0Forward
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
import Theorems.hex_8a.hex_6c.Thm_P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
private theorem one_le_C_chainMain (hd : 2 < (d : ℝ)) : 1 ≤ C_chainMain (d := d) hd := by
  unfold C_chainMain
  have h0 : 1 ≤ C_weakHarnack0Forward (d := d) hd :=
    one_le_C_weakHarnack0Forward (d := d) hd
  have h1 : 1 ≤ C_weakHarnack0 (d := d) ^ 3 := by
    have := one_le_C_weakHarnack0 (d := d)
    nlinarith [this, sq_nonneg (C_weakHarnack0 (d := d))]
  have h01 : 1 ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := by
    nlinarith [h0, h1]
  have h01_nonneg : 0 ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) h01
  have hgeom : 1 ≤ C_chainGeom (d := d) hd := by
    unfold C_chainGeom
    have h1 :
        1 ≤ (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 := by
      have hbase : 1 ≤ ((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1 := by
        have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ (-(d : ℝ))) := by
          positivity
        linarith
      nlinarith [hbase]
    have h2 :
        1 ≤ (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      have hbase : 1 ≤ volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1 := by
        have hnonneg : 0 ≤ volume.real (ball (0 : E) (1 / 2 : ℝ)) := by
          exact measureReal_nonneg
        linarith
      nlinarith [hbase]
    have h3 :
        1 ≤
          (c_crossover' d ^ 2 + 1) ^
            ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2)) := by
      have hbase : 1 ≤ c_crossover' d ^ 2 + 1 := by
        have hnonneg : 0 ≤ c_crossover' d ^ 2 := sq_nonneg _
        linarith
      have hexp_nonneg :
          0 ≤ (((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2) := by
        have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
        positivity
      exact Real.one_le_rpow hbase hexp_nonneg
    have h4 : 1 ≤ (2 : ℝ) ^ ((d : ℝ) * moserChi d) := by
      have hexp_nonneg : 0 ≤ (d : ℝ) * moserChi d := by
        have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
        positivity
      exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nonneg
    have h12 :
        1 ≤
          (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
            (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      nlinarith [h1, h2]
    have h12_nonneg :
        0 ≤
          (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
            (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      positivity
    calc
      (1 : ℝ)
          ≤ (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := h12
      _ = ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2) * 1 := by ring
      _ ≤ ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2) *
            (c_crossover' d ^ 2 + 1) ^
              ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2)) := by
            exact mul_le_mul_of_nonneg_left h3 h12_nonneg
      _ = ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 *
              (c_crossover' d ^ 2 + 1) ^
                ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2))) := by
            ring
  have hmid_nonneg : 0 ≤
      C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d := by
    have hcross_nonneg : 0 ≤ C_crossover' d := le_trans (by norm_num) one_le_C_crossover'
    exact mul_nonneg h01_nonneg hcross_nonneg
  calc
    (1 : ℝ) ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := h01
    _ = (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3) * 1 := by ring
    _ ≤ (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3) * C_crossover' d := by
        exact mul_le_mul_of_nonneg_left one_le_C_crossover' h01_nonneg
    _ = (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d) * 1 := by ring
    _ ≤ (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d) *
          C_chainGeom (d := d) hd := by
        exact mul_le_mul_of_nonneg_left hgeom hmid_nonneg
private theorem C_chainMain_le_C_chain (hd : 2 < (d : ℝ)) :
    C_chainMain (d := d) hd ≤ C_chain (d := d) hd := by
  let β : ℝ := (d : ℝ) * moserChi d
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
    positivity
  have hmain_nonneg : 0 ≤ C_chainMain (d := d) hd := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_chainMain (d := d) hd)
  have hbase_pos : 0 < (1 - c_crossover' d) / 2 := by
    have hc_lt_one : c_crossover' d < 1 := c_crossover'_lt_one (d := d)
    linarith
  have hpow_pos : 0 < ((1 - c_crossover' d) / 2) ^ β := by
    exact Real.rpow_pos_of_pos hbase_pos _
  have hbase_le_one : (1 - c_crossover' d) / 2 ≤ 1 := by
    have hc_pos : 0 < c_crossover' d := c_crossover'_pos (d := d)
    linarith
  have hpow_le_one : ((1 - c_crossover' d) / 2) ^ β ≤ 1 := by
    exact Real.rpow_le_one hbase_pos.le hbase_le_one hβ_nonneg
  have hinv_ge_one : 1 ≤ (((1 - c_crossover' d) / 2) ^ β)⁻¹ := by
    exact (one_le_inv₀ hpow_pos).2 hpow_le_one
  calc
    C_chainMain (d := d) hd
        = C_chainMain (d := d) hd * 1 := by ring
    _ ≤ C_chainMain (d := d) hd * (((1 - c_crossover' d) / 2) ^ β)⁻¹ := by
          exact mul_le_mul_of_nonneg_left hinv_ge_one hmain_nonneg
    _ = C_chain (d := d) hd := by
          unfold C_chain
          simp [β]
private theorem one_le_C_chain (hd : 2 < (d : ℝ)) : 1 ≤ C_chain (d := d) hd := by
  exact le_trans (one_le_C_chainMain (d := d) hd) (C_chainMain_le_C_chain (d := d) hd)
private theorem C_weakHarnack_eq_C_chain_rpow (hd : 2 < (d : ℝ)) :
    C_weakHarnack (d := d) hd = C_chain (d := d) hd ^ (1 / c_crossover' d) := by
  rfl
set_option maxHeartbeats 755000
private theorem rpow_le_rpow_of_exponent
    {x C y a p : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hp : 0 < p) (_ha : 0 ≤ a)
    (h : x ^ a ≤ C * y ^ p) :
    x ^ (a / p) ≤ C ^ (1 / p) * y := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hinvp : 0 < 1 / p := div_pos one_pos hp
  have h_raised : (x ^ a) ^ (1 / p) ≤ (C * y ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx a) h hinvp.le
  have lhs_eq : (x ^ a) ^ (1 / p) = x ^ (a / p) := by
    rw [← Real.rpow_mul hx]; ring_nf
  have rhs_eq : (C * y ^ p) ^ (1 / p) = C ^ (1 / p) * y := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg hy p), ← Real.rpow_mul hy]
    congr 1; field_simp [hp_ne]; rw [Real.rpow_one]
  linarith
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 755000
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1))
    {u : E → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (∫ x in ball (0 : E) (1 / 4 : ℝ),
        |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume) ^
          (((d : ℝ) - 2) / (q * (d : ℝ))) ≤
      (C_weakHarnack d hd / (1 - q) ^ (weak_harnack_decay_exp d)) ^
        (A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u (volume.restrict (ball (0 : E) (1 / 4 : ℝ))) := by
  set p₀ := weakHarnackP0 A with hp₀_def
  have hp₀_pos : 0 < p₀ := p₀_pos A
  have hinv_p₀ : 1 / p₀ = A.1.Λ ^ ((1 : ℝ) / 2) / c_crossover' d := by
    rw [hp₀_def, weakHarnackP0]; field_simp
  -- The chain at the p₀ level, using C_chain (un-powered constant).
  have hchain := weak_harnack_chain hd A hq hq1 hu_pos hsuper
  -- Abbreviations.
  set I := ∫ x in ball (0 : E) (1 / 4 : ℝ),
      |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume
  set α := p₀ * (((d : ℝ) - 2) / (q * (d : ℝ)))
  set inf_u := essInf u (volume.restrict (ball (0 : E) (1 / 4 : ℝ)))
  -- hchain: I^α ≤ (C_chain/(1-q)^d) · inf_u^{p₀}
  -- Raise to 1/p₀: I^{α/p₀} ≤ (C_chain/(1-q)^d)^{1/p₀} · inf_u
  have hI_nonneg : 0 ≤ I := integral_nonneg fun x => by positivity
  have hC_nonneg : 0 ≤ C_chain (d := d) hd / (1 - q) ^ ((d : ℝ) * moserChi d) := by
    exact div_nonneg (le_trans (by norm_num) (one_le_C_chain (d := d) hd))
      (Real.rpow_nonneg (by linarith) _)
  have hinf_nonneg : 0 ≤ inf_u := by
    have hμ_ne_zero :
        volume.restrict (ball (0 : E) (1 / 4 : ℝ)) ≠ 0 := by
      intro hzero
      have hball_zero : volume (ball (0 : E) (1 / 4 : ℝ)) = 0 := by
        simpa [Measure.restrict_apply_univ] using
          congrArg (fun μ : Measure E => μ Set.univ) hzero
      exact (Metric.measure_ball_pos volume (0 : E) (by norm_num : 0 < (1 / 4 : ℝ))).ne'
        hball_zero
    have hquarter_nonneg :
        ∀ᵐ x ∂(volume.restrict (ball (0 : E) (1 / 4 : ℝ))), (0 : ℝ) ≤ u x := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (hu_pos x ((Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) hx)).le
    exact le_essInf_real_of_ae_le (d := d) hμ_ne_zero hquarter_nonneg
  have hα_nonneg : 0 ≤ α := mul_nonneg hp₀_pos.le (div_nonneg (by linarith) (by positivity))
  have hstep := rpow_le_rpow_of_exponent hI_nonneg hC_nonneg hinf_nonneg hp₀_pos hα_nonneg hchain
  -- hstep: I^{α/p₀} ≤ (C_chain/(1-q)^d)^{1/p₀} · inf_u
  -- α/p₀ = (d-2)/(qd).
  have hα_div : α / p₀ = ((d : ℝ) - 2) / (q * (d : ℝ)) := by
    simp only [α]; field_simp
  rw [hα_div] at hstep
  -- Key identity: (C_chain/(1-q)^d)^{1/p₀} = (C_chain^{1/c'}/(1-q)^{d/c'})^{Λ^{1/2}}
  -- Since C_weakHarnack = C_chain^{1/c'}, this is (C_wH/(1-q)^{d/c'})^{Λ^{1/2}}.
  -- So hstep gives exactly the stated bound.
  have hconst_eq :
      (C_chain (d := d) hd / (1 - q) ^ ((d : ℝ) * moserChi d)) ^ (1 / p₀) =
        (C_weakHarnack d hd / (1 - q) ^ (weak_harnack_decay_exp d)) ^
          (A.1.Λ ^ ((1 : ℝ) / 2)) := by
    -- 1/p₀ = Λ^{1/2}/c'. So LHS = (C_chain/(1-q)^d)^{Λ^{1/2}/c'}.
    -- Distribute: = C_chain^{Λ^{1/2}/c'} · (1-q)^{-d·Λ^{1/2}/c'}.
    -- C_chain^{Λ^{1/2}/c'} = (C_chain^{1/c'})^{Λ^{1/2}} = C_wH^{Λ^{1/2}}.
    -- (1-q)^{-d·Λ^{1/2}/c'} = ((1-q)^{d/c'})^{-Λ^{1/2}}.
    -- Combined: (C_wH · (1-q)^{-d/c'})^{Λ^{1/2}} = (C_wH/(1-q)^{d/c'})^{Λ^{1/2}}.
    rw [hinv_p₀]
    -- Goal: (C_chain d / (1 - q) ^ (d : ℝ)) ^ (A.1.Λ ^ ((1:ℝ)/2) / c_crossover' d) =
    --       (C_weakHarnack d / (1 - q) ^ weak_harnack_decay_exp d) ^ (A.1.Λ ^ ((1:ℝ)/2))
    have hc'_pos := c_crossover'_pos (d := d)
    have hc'_ne : c_crossover' (d := d) ≠ 0 := ne_of_gt hc'_pos
    have h1q_pos : 0 < 1 - q := by linarith
    have h1q_nonneg : 0 ≤ 1 - q := h1q_pos.le
    have hbase_nonneg : 0 ≤ C_chain (d := d) hd / (1 - q) ^ ((d : ℝ) * moserChi d) :=
      div_nonneg (le_trans (by norm_num) (one_le_C_chain (d := d) hd)) (by positivity)
    have hexp_rw : A.1.Λ ^ ((1:ℝ)/2) / c_crossover' d =
        (1 / c_crossover' d) * A.1.Λ ^ ((1:ℝ)/2) := by
      rw [div_eq_inv_mul]; congr 1; exact (one_div _).symm
    rw [hexp_rw]
    rw [Real.rpow_mul hbase_nonneg]
    -- Goal: ((C_chain d / (1 - q) ^ (d : ℝ)) ^ (1 / c_crossover' d)) ^ (Λ^{1/2}) =
    --       (C_weakHarnack d / (1 - q) ^ weak_harnack_decay_exp d) ^ (Λ^{1/2})
    congr 1
    -- Goal: (C_chain d / (1 - q) ^ (d : ℝ)) ^ (1 / c_crossover' d) =
    --       C_weakHarnack d / (1 - q) ^ weak_harnack_decay_exp d
    rw [Real.div_rpow (le_trans (by norm_num) (one_le_C_chain (d := d) hd))
        (Real.rpow_nonneg h1q_nonneg _)]
    -- Goal: C_chain d ^ (1/c') / ((1-q)^d)^{1/c'} = C_wH / (1-q)^{d/c'}
    rw [← C_weakHarnack_eq_C_chain_rpow (d := d) hd]
    have : ((1 - q) ^ ((d : ℝ) * moserChi d)) ^ (1 / c_crossover' d) =
        (1 - q) ^ weak_harnack_decay_exp d := by
      rw [← Real.rpow_mul h1q_nonneg]
      unfold weak_harnack_decay_exp
      congr 1
      rw [mul_one_div]
    rw [this]
  rw [hconst_eq] at hstep
  exact hstep
end DeGiorgi
