-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step_env_lo
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:20:50.47394+00:00
-- url     : https://prove2.me/submissions/8be9147c-8ebd-41ca-b3ae-4ab260ad2528
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f7.hex_1e.Def_stepEnvBranches
import Theorems.hex_88.hex_c0.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rk
import Theorems.hex_68.hex_fc.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_lo3


namespace OfflineStochMatch.Attenuation.EnvProof

lemma one_sub_le_exp_quad (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ≤ Real.exp (-(x + x ^ 2 / 2)) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith) (n := 3) (by norm_num)
  have hx : |x| = x := abs_of_nonneg h0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hx] at hb
  norm_num [Nat.factorial] at hb
  have hu : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
    have := (abs_le.1 hb).2; nlinarith
  have hkey : Real.exp x * (1 - x) ≤ 1 - x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hu (by linarith : (0:ℝ) ≤ 1 - x)
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4]
  have hq : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
    have := Real.add_one_le_exp (-(x ^ 2 / 2)); linarith
  have hsplit : Real.exp (-(x + x ^ 2 / 2)) = Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-x)
  rw [hsplit]
  calc 1 - x = Real.exp (-x) * (Real.exp x * (1 - x)) := by rw [← mul_assoc, hex, one_mul]
    _ ≤ Real.exp (-x) * (1 - x ^ 2 / 2) := mul_le_mul_of_nonneg_left hkey hpos.le
    _ ≤ Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_left hq hpos.le

/-- Per-edge lower envelope (log-concavity). -/
lemma edge_lo (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab0 : 0 < ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (v + Real.log (1 - v * ab) / ab) * (x / (1 - p * x / 2))
      ≤ v * (x / (1 - p * x / 2)) + Real.log (1 - v * x) := by
  have hq : 0 < 1 - p * x / 2 := by nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hxκ : x ≤ κ := by
    have h0 : 0 ≤ κ := div_nonneg hx0 hq.le
    have := mul_nonneg h0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hpos : 0 < 1 - v * ab := hvab
  have hL : Real.log (1 - v * ab) ≤ 0 :=
    Real.log_nonpos hpos.le (by have := mul_nonneg hv0 hab0.le; linarith)
  set t := x / ab with ht
  have ht0 : 0 ≤ t := div_nonneg hx0 hab0.le
  have ht1 : t ≤ 1 := (div_le_one hab0).2 hxa
  have htab : t * ab = x := div_mul_cancel₀ _ hab0.ne'
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 hpos) (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - t) * 1 + t * (1 - v * ab) = 1 - v * x := by
    rw [← htab]; ring
  rw [harg] at hconc
  -- t * log ≥ (κ/ab) * log
  have h2 : (κ / ab) * Real.log (1 - v * ab) ≤ t * Real.log (1 - v * ab) := by
    apply mul_le_mul_of_nonpos_right _ hL
    exact div_le_div_of_nonneg_right hxκ hab0.le
  have e1 : (v + Real.log (1 - v * ab) / ab) * κ = v * κ + (κ / ab) * Real.log (1 - v * ab) := by
    field_simp
  rw [e1]; linarith

/-- Per-edge upper envelope. -/
lemma edge_hi (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v * (x / (1 - p * x / 2)) + Real.log (1 - v * x)
      ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (x / (1 - p * x / 2)) := by
  have hab0 : 0 ≤ ab := le_trans hx0 hxa
  have hvx' : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hq : 0 < 1 - p * x / 2 := by
    have h1 : x ≤ 1 := le_trans hxa hab1
    nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hκ0 : 0 ≤ κ := div_nonneg hx0 hq.le
  have hxκ : x ≤ κ := by
    have := mul_nonneg hκ0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hvx : v * x ≤ x := mul_le_of_le_one_left hx0 hv1
  have hvx0 : 0 ≤ v * x := mul_nonneg hv0 hx0
  have hpos : 0 < 1 - v * x := by linarith
  have hlog : Real.log (1 - v * x) ≤ -(v * x + (v * x) ^ 2 / 2) := by
    have h := one_sub_le_exp_quad (v * x) hvx0 (by linarith)
    have := Real.log_le_log hpos h
    rwa [Real.log_exp] at this
  -- algebra
  have hd : κ - x = p * κ * x / 2 := by linear_combination hκq
  have hx2 : κ * x - κ * x ^ 2 / 2 ≤ x ^ 2 := by
    have : x ^ 2 = κ * x - p * κ * x ^ 2 / 2 := by linear_combination (-x) * hκq
    have h3 : p * κ * x ^ 2 ≤ κ * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 (sq_nonneg x)); nlinarith
    linarith
  have hM : 0 ≤ κ * (ab - x) / 2 := by have := mul_nonneg hκ0 (sub_nonneg.2 hxa); linarith
  have hbr : κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2 ≤ κ * (ab - x) / 2 := by
    have : x ^ 2 ≤ ab ^ 2 := pow_le_pow_left₀ hx0 hxa 2
    have h4 : κ * x ^ 2 ≤ κ * ab ^ 2 := mul_le_mul_of_nonneg_left this hκ0
    linarith
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have s1 : v ^ 2 * (κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2) ≤ v ^ 2 * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_left hbr (sq_nonneg v)
  have s2 : v ^ 2 * (κ * (ab - x) / 2) ≤ v * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_right hv2 hM
  have s3 : v * (p * κ * x / 2) ≤ v * (κ * x / 2) := by
    apply mul_le_mul_of_nonneg_left _ hv0
    have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 hx0); linarith
  have e : v * κ - v * x = v * (p * κ * x / 2) := by rw [← hd]; ring
  nlinarith [s1, s2, s3, e, hlog]

lemma prod_eq_exp {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (v : ℝ)
    (h : ∀ g ∈ E, 0 < 1 - v * a g) :
    ∏ g ∈ E, (1 - v * a g) = Real.exp (∑ g ∈ E, Real.log (1 - v * a g)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun g hg => (Real.exp_log (h g hg)).symm)

theorem envelope {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (ab v Kc : ℝ)
    (hab0 : 0 < ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2)) := by
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  rw [prod_eq_exp E a v hpos, ← Real.exp_add]
  have hsum : -(v * Kc) + ∑ g ∈ E, Real.log (1 - v * a g)
      = -(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum]
  constructor
  · apply Real.exp_le_exp.2
    have : (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2)
        ≤ ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_lo (a g) (p g) ab v h1 h2 hab0 hab1 hvab h3 h4 hv0 hv1
    linarith
  · apply Real.exp_le_exp.2
    have : ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g))
        ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_hi (a g) (p g) ab v h1 h2 hab1 hvab h3 h4 hv0 hv1
    linarith

end OfflineStochMatch.Attenuation.EnvProof


namespace OfflineStochMatch.Attenuation.IbpProof

open intervalIntegral

/-- Derivative of the survival product `Φ(v) = e^{-v Kc} ∏ (1 - v a_g)`. -/
lemma hasDeriv_Phi {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (Kc x : ℝ) :
    HasDerivAt (fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
      (-Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h)) x := by
  have hP := HasDerivAt.fun_finsetProd (u := E) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
  have hE : HasDerivAt (fun v => Real.exp (-(v * Kc))) (Real.exp (-(x * Kc)) * (-Kc)) x := by
    have := ((hasDerivAt_id' x).mul_const Kc).neg.exp
    simpa using this
  refine (hE.mul hP).congr_deriv ?_
  simp only [smul_eq_mul]
  rw [show (∑ i ∈ E, (∏ j ∈ E.erase i, (1 - x * a j)) * -a i)
      = -∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro g _; ring]
  ring

lemma hasDeriv_beta (a κ x : ℝ) :
    HasDerivAt (fun v => 1 - v * a - Real.exp (-(v * κ)))
      (κ * Real.exp (-(x * κ)) - a) x := by
  have h1 := ((hasDerivAt_id' x).mul_const a).const_sub 1
  have h2 : HasDerivAt (fun v => Real.exp (-(v * κ))) (Real.exp (-(x * κ)) * (-κ)) x := by
    simpa using ((hasDerivAt_id' x).mul_const κ).neg.exp
  refine (h1.sub h2).congr_deriv ?_
  simp; ring


/-- The integration-by-parts identity behind the step lemma. -/
lemma ibp_identity {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af pf κ Kc Rc : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ)))))
      = -(Real.exp (-Kc) * (∏ g ∈ E, (1 - a g))) * (1 - af - Real.exp (-κ))
        + pf * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) *
            (κ * Real.exp (-(v * κ)) - af))
        - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ)))) := by
  set Φ : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) with hΦ
  set Φ' : ℝ → ℝ := fun x => -Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) with hΦ'
  set β : ℝ → ℝ := fun v => 1 - v * af - Real.exp (-(v * κ)) with hβ
  set w : ℝ → ℝ := fun x => κ * Real.exp (-(x * κ)) - af with hw
  set Pt : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ))) with hPt
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v => Φ v * β v) (Φ' x * β x + Φ x * w x) x := by
    intro x _
    exact (hasDeriv_Phi E a Kc x).mul (hasDeriv_beta af κ x)
  have hcont1 : Continuous (fun x => Φ' x * β x + Φ x * w x) := by
    simp only [hΦ, hΦ', hβ, hw]; fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable 0 1)
  have hc2 : Continuous (fun v => Φ v * w v) := by simp only [hΦ, hw]; fun_prop
  have hc3 : Continuous Pt := by simp only [hPt]; fun_prop
  have hpt : ∀ v, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ))))
        = pf * (Φ v * w v) - (Φ' v * β v + Φ v * w v) - Pt v := by
    intro v
    have hS : (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
        = (∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - v * a h))
          - ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro g _; ring
    simp only [hΦ, hΦ', hβ, hw, hPt]
    rw [hS]; ring
  rw [intervalIntegral.integral_congr (fun v _ => hpt v)]
  have hA : Continuous (fun x => pf * (Φ x * w x)) := continuous_const.mul hc2
  have hB : Continuous (fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x)) := hA.sub hcont1
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x))
      (g := Pt) (hB.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x))
      (g := fun x => Φ' x * β x + Φ x * w x) (hA.intervalIntegrable 0 1)
      (hcont1.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const_mul, hFTC]
  simp only [hΦ, hβ, hw, hPt]
  simp
  ring

end OfflineStochMatch.Attenuation.IbpProof


namespace OfflineStochMatch.Attenuation.RedProof

open OfflineStochMatch.Attenuation.EnvProof

/-- Scalar selection: if the true survival `Q` and survival×hazard `QH` obey the envelope
bounds, then the true integrand dominates both envelope bounds. -/
lemma sel (Q QH Qlo Qhi Rr hl hu1 hu2 α β : ℝ) (hQ0 : 0 ≤ Q) (hlo : Qlo ≤ Q) (hhi : Q ≤ Qhi)
    (hRr : 0 ≤ Rr) (hl0 : 0 ≤ hl) (hu10 : 0 ≤ hu1)
    (hlq : Q * hl * Rr ≤ QH) (huq : QH ≤ Q * hu1 * Rr) (hu2q : QH ≤ Qhi * hu2 * Rr) :
    max (min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β))))
      (min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β))
      ≤ Q * α + QH * β := by
  apply max_le
  · -- coupled bound
    have h1 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ QH * β := by
      rcases le_total 0 β with hb | hb
      · have := mul_le_mul_of_nonneg_right hlq hb
        have h2 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ Q * (Rr * (hl * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hRr) hQ0
        nlinarith
      · have := mul_le_mul_of_nonpos_right huq hb
        have h2 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ Q * (Rr * (hu1 * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hRr) hQ0
        nlinarith
    set g := α + Rr * min (hl * β) (hu1 * β)
    have h3 : min (Qlo * g) (Qhi * g) ≤ Q * g := by
      rcases le_total 0 g with hg | hg
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlo hg)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhi hg)
    have : Q * g = Q * α + Q * (Rr * min (hl * β) (hu1 * β)) := by ring
    linarith
  · have h1 : min (Qlo * α) (Qhi * α) ≤ Q * α := by
      rcases le_total 0 α with hg | hg
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlo hg)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhi hg)
    have h2 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) ≤ QH * β := by
      rcases le_total 0 β with hb | hb
      · have e1 : Qlo * hl * Rr ≤ Q * hl * Rr :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hl0) hRr
        have e2 := mul_le_mul_of_nonneg_right (e1.trans hlq) hb
        have e3 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) ≤ Rr * (Qlo * hl * β) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hRr
        nlinarith
      · have e1 : QH ≤ Qhi * min hu1 hu2 * Rr := by
          rcases min_choice hu1 hu2 with h | h
          · rw [h]
            have : Q * hu1 * Rr ≤ Qhi * hu1 * Rr :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hu10) hRr
            linarith
          · rw [h]; exact hu2q
        have e2 := mul_le_mul_of_nonpos_right e1 hb
        have e3 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β)
            ≤ Rr * (Qhi * min hu1 hu2 * β) := mul_le_mul_of_nonneg_left (min_le_right _ _) hRr
        nlinarith
    linarith

/-- Hazard ratio bounds. -/
lemma hratio (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hvab : 0 < 1 - v * ab) :
    min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ (1 - p * x / 2) / (1 - v * x) ∧
      (1 - p * x / 2) / (1 - v * x) ≤ 1 / (1 - v * ab) := by
  have hvx : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hpx : 0 < 1 - v * x := by linarith
  have hx1 : x ≤ 1 := le_trans hxa hab1
  constructor
  · have hF : (1 - x / 2) / (1 - v * x) ≤ (1 - p * x / 2) / (1 - v * x) := by
      apply div_le_div_of_nonneg_right _ hpx.le
      have := mul_le_mul_of_nonneg_right hp1 hx0; linarith
    refine le_trans ?_ hF
    rcases le_total (1 / 2) v with hv | hv
    · apply (min_le_left _ _).trans
      rw [le_div_iff₀ hpx]
      nlinarith
    · apply (min_le_right _ _).trans
      rw [div_le_div_iff₀ hvab hpx]
      nlinarith [mul_nonneg (sub_nonneg.2 hxa) (sub_nonneg.2 hv)]
  · rw [div_le_div_iff₀ hpx hvab]
    have : 0 ≤ p * x / 2 := by positivity
    nlinarith


/-- The envelope integrand is below `Q α + QH β` once the envelope bounds hold. -/
lemma pw_scalar (a p K R v Q QH : ℝ) (κ Kr Rr ab m M Qlo Qhi hl hu1 hu2 α β : ℝ)
    (hκ : κ = a / (1 - p * a / 2)) (hKr : Kr = K - κ) (hRr' : Rr = R - (1 - p) * κ)
    (hab : ab = min a Kr) (hm : m = v + Real.log (1 - v * ab) / ab)
    (hM : M = v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)
    (hQlo : Qlo = Real.exp (-(v * Kr) + m * Kr)) (hQhi : Qhi = Real.exp (-(v * Kr) + M * Kr))
    (hhl : hl = min 1 ((1 - ab / 2) / (1 - v * ab))) (hhu1 : hu1 = 1 / (1 - v * ab))
    (hhu2 : hu2 = Real.exp (max (v - M) 0 * (ab / (1 - ab / 2))))
    (hα : α = (1 - p) * (a - κ * Real.exp (-(v * κ))))
    (hβ : β = 1 - v * a - Real.exp (-(v * κ)))
    (hQ0 : 0 ≤ Q) (hlo : Qlo ≤ Q) (hhi : Q ≤ Qhi)
    (hRr : 0 ≤ Rr) (hl0 : 0 ≤ hl) (hu10 : 0 ≤ hu1)
    (hlq : Q * hl * Rr ≤ QH) (huq : QH ≤ Q * hu1 * Rr) (hu2q : QH ≤ Qhi * hu2 * Rr) :
    stepEnvIntegrand a p K R v ≤ Q * α + QH * β := by
  have key := sel Q QH Qlo Qhi Rr hl hu1 hu2 α β hQ0 hlo hhi hRr hl0 hu10 hlq huq hu2q
  subst hα hβ hhu2 hhu1 hhl hQlo hQhi hM hm hab hRr' hKr hκ
  exact key


/-- One edge: the hazard term against the full product. -/
lemma term (x pg v ab P Pf : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hpg0 : 0 ≤ pg)
    (hpg1 : pg ≤ 1) (hv0 : 0 ≤ v) (hvab : 0 < 1 - v * ab) (hP : Pf = (1 - v * x) * P) (hP0 : 0 ≤ P) :
    min 1 ((1 - ab / 2) / (1 - v * ab)) * ((1 - pg) * (x / (1 - pg * x / 2))) * Pf ≤ (1 - pg) * x * P ∧
      (1 - pg) * x * P ≤ 1 / (1 - v * ab) * ((1 - pg) * (x / (1 - pg * x / 2))) * Pf := by
  obtain ⟨h1, h2⟩ := hratio x pg ab v hx0 hxa hab1 hpg0 hpg1 hv0 hvab
  have hx1 : x ≤ 1 := le_trans hxa hab1
  have hq : 0 < 1 - pg * x / 2 := by
    have := mul_le_mul hpg1 hx1 hx0 zero_le_one; linarith
  have hvx : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hpx : 0 < 1 - v * x := by linarith
  have hX : 0 ≤ (1 - pg) * (x / (1 - pg * x / 2)) * Pf := by
    rw [hP]; have := sub_nonneg.2 hpg1; positivity
  have key : (1 - pg) * x * P
      = (1 - pg * x / 2) / (1 - v * x) * ((1 - pg) * (x / (1 - pg * x / 2)) * Pf) := by
    have e1 : (1 - pg * x / 2) ≠ 0 := hq.ne'
    have e2 : (1 - v * x) ≠ 0 := hpx.ne'
    have e3 : (2 - pg * x) * (1 - x * v) ≠ 0 :=
      mul_ne_zero (by intro h; apply e1; linarith) (by intro h; apply e2; linarith)
    rw [hP, div_mul_eq_mul_div, eq_div_iff e2]
    have hc : x / (1 - pg * x / 2) * (1 - pg * x / 2) = x := div_mul_cancel₀ _ e1
    linear_combination (-(1 - pg) * (1 - v * x) * P) * hc
  rw [key, mul_assoc, mul_assoc (1 / (1 - v * ab))]
  exact ⟨mul_le_mul_of_nonneg_right h1 hX, mul_le_mul_of_nonneg_right h2 hX⟩

lemma kap_facts (x pg : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hpg0 : 0 ≤ pg) (hpg1 : pg ≤ 1) :
    0 < 1 - pg * x / 2 ∧ x ≤ x / (1 - pg * x / 2) ∧ 0 ≤ x / (1 - pg * x / 2) := by
  have hq : 0 < 1 - pg * x / 2 := by
    have := mul_le_mul hpg1 hx1 hx0 zero_le_one; linarith
  refine ⟨hq, ?_, div_nonneg hx0 hq.le⟩
  rw [le_div_iff₀ hq]
  have : 0 ≤ pg * x / 2 := by positivity
  nlinarith

lemma kap_le (x pg ab : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hpg0 : 0 ≤ pg)
    (hpg1 : pg ≤ 1) : x / (1 - pg * x / 2) ≤ ab / (1 - ab / 2) := by
  have hx1 : x ≤ 1 := le_trans hxa hab1
  have hq : 0 < 1 - pg * x / 2 := (kap_facts x pg hx0 hx1 hpg0 hpg1).1
  have hq2 : 0 < 1 - ab / 2 := by linarith
  rw [div_le_div_iff₀ hq hq2]
  have := mul_le_mul_of_nonneg_left hpg1 hx0
  nlinarith

/-- Hazard-weighted sum vs. survival × rate, both directions. -/
lemma QH_lohi {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc Rc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hRc : 0 ≤ Rc) (hab0 : 0 ≤ ab) :
    Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) * min 1 ((1 - ab / 2) / (1 - v * ab)) *
        (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
      ≤ Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) ∧
    Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) * (1 / (1 - v * ab)) *
        (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc) := by
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  set Pf := ∏ g ∈ E, (1 - v * a g) with hPf
  have hPf0 : 0 ≤ Pf := Finset.prod_nonneg fun g hg => (hpos g hg).le
  have hT : ∀ g ∈ E,
      min 1 ((1 - ab / 2) / (1 - v * ab)) * ((1 - p g) * (a g / (1 - p g * a g / 2))) * Pf
        ≤ (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h) ∧
      (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)
        ≤ 1 / (1 - v * ab) * ((1 - p g) * (a g / (1 - p g * a g / 2))) * Pf := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    exact term (a g) (p g) v ab _ Pf h1 h2 hab1 h3 h4 hv0 hvab
      (Finset.mul_prod_erase E (fun g => 1 - v * a g) hg).symm
      (Finset.prod_nonneg fun h hh => (hpos h (Finset.mem_of_mem_erase hh)).le)
  have hS1 := Finset.sum_le_sum fun g hg => (hT g hg).1
  have hS2 := Finset.sum_le_sum fun g hg => (hT g hg).2
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hS1 hS2
  have hhl1 : min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ 1 := min_le_left _ _
  have hhu1 : 1 ≤ 1 / (1 - v * ab) := by
    rw [le_div_iff₀ hvab]; have := mul_nonneg hv0 hab0; linarith
  have he : 0 ≤ Real.exp (-(v * Kc)) := (Real.exp_pos _).le
  have hc1 : min 1 ((1 - ab / 2) / (1 - v * ab)) * Rc * Pf ≤ 1 * Rc * Pf :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhl1 hRc) hPf0
  have hc2 : 1 * Rc * Pf ≤ 1 / (1 - v * ab) * Rc * Pf :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhu1 hRc) hPf0
  constructor
  · calc _ = Real.exp (-(v * Kc)) * (Pf * min 1 ((1 - ab / 2) / (1 - v * ab)) *
          (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he
  · calc _ ≤ Real.exp (-(v * Kc)) * (Pf * (1 / (1 - v * ab)) *
          (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)) :=
            mul_le_mul_of_nonneg_left (by linarith) he
      _ = _ := by ring


lemma m_nonpos (v ab : ℝ) (hab0 : 0 < ab) (hvab : 0 < 1 - v * ab) :
    v + Real.log (1 - v * ab) / ab ≤ 0 := by
  have h := Real.log_le_sub_one_of_pos hvab
  have : Real.log (1 - v * ab) / ab ≤ -v := by
    rw [div_le_iff₀ hab0]; linarith
  linarith

lemma M_nonneg (v ab : ℝ) (hab0 : 0 ≤ ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 := by
  have := sub_nonneg.2 hv1
  positivity

/-- Survival envelope with the total rest load `S + Kc`. -/
lemma Q_lohi {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab0 : 0 < ab) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hKc : 0 ≤ Kc) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)) := by
  obtain ⟨e1, e2⟩ := envelope E a p ab v Kc hab0 hab1 hvab hv0 hv1 h
  have hm := m_nonpos v ab hab0 hvab
  have hM := M_nonneg v ab hab0.le hv0 hv1
  constructor
  · refine le_trans (Real.exp_le_exp.2 ?_) e1
    have := mul_nonpos_of_nonpos_of_nonneg hm hKc
    nlinarith
  · refine le_trans e2 (Real.exp_le_exp.2 ?_)
    have := mul_nonneg hM hKc
    nlinarith

/-- The joint bound on the hazard-weighted sum via the envelope of each `E.erase g`. -/
lemma QH_hu2 {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc Rc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab0 : 0 < ab) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hKc : 0 ≤ Kc) (hRc : 0 ≤ Rc) :
    Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
          + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        * Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 * (ab / (1 - ab / 2)))
        * (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc) := by
  set M := v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 with hM
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hS
  set Qh := Real.exp (-(v * (S + Kc)) + M * (S + Kc)) with hQh
  set c := ab / (1 - ab / 2) with hc
  set H := Real.exp (max (v - M) 0 * c) with hH
  have hM0 : 0 ≤ M := M_nonneg v ab hab0.le hv0 hv1
  have hc0 : 0 ≤ c := div_nonneg hab0.le (by linarith)
  have hmx : 0 ≤ max (v - M) 0 := le_max_right _ _
  have hH1 : 1 ≤ H := Real.one_le_exp (mul_nonneg hmx hc0)
  have hQh0 : 0 ≤ Qh := (Real.exp_pos _).le
  have he : 0 ≤ Real.exp (-(v * Kc)) := (Real.exp_pos _).le
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  -- Rc part
  have hR0 : Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ≤ Qh * H := by
    have := (Q_lohi E a p v Kc ab h hab0 hab1 hvab hv0 hv1 hKc).2
    calc _ ≤ Qh := this
      _ = Qh * 1 := (mul_one _).symm
      _ ≤ Qh * H := mul_le_mul_of_nonneg_left hH1 hQh0
  -- per-edge part
  have hT : ∀ g ∈ E, (1 - p g) * a g * (Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ (1 - p g) * (a g / (1 - p g * a g / 2)) * (Qh * H) := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    have hE' : ∀ k ∈ E.erase g, 0 ≤ a k ∧ a k ≤ ab ∧ 0 ≤ p k ∧ p k ≤ 1 :=
      fun k hk => h k (Finset.mem_of_mem_erase hk)
    have env := (envelope (E.erase g) a p ab v Kc hab0 hab1 hvab hv0 hv1 hE').2
    obtain ⟨hq, hxk, hk0⟩ := kap_facts (a g) (p g) h1 (le_trans h2 hab1) h3 h4
    have hkc := kap_le (a g) (p g) ab h1 h2 hab1 h3 h4
    have hSg := Finset.add_sum_erase E (fun g => a g / (1 - p g * a g / 2)) hg
    set Sg := ∑ k ∈ E.erase g, a k / (1 - p k * a k / 2)
    set κg := a g / (1 - p g * a g / 2)
    have hexp : -(v * (Sg + Kc)) + M * Sg ≤ -(v * (S + Kc)) + M * (S + Kc) + max (v - M) 0 * c := by
      have i1 : max (v - M) 0 * κg ≤ max (v - M) 0 * c := mul_le_mul_of_nonneg_left hkc hmx
      have i2 : (v - M) * κg ≤ max (v - M) 0 * κg := mul_le_mul_of_nonneg_right (le_max_left _ _) hk0
      have i3 : 0 ≤ M * Kc := mul_nonneg hM0 hKc
      have hSS : S = κg + Sg := hSg.symm
      rw [hSS]; nlinarith
    have hb : Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h) ≤ Qh * H := by
      refine le_trans env ?_
      rw [hQh, hH, ← Real.exp_add]
      exact Real.exp_le_exp.2 hexp
    have hpg : 0 ≤ 1 - p g := sub_nonneg.2 h4
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxk hpg) hb
      (mul_nonneg he (Finset.prod_nonneg fun k hk => (hpos k (Finset.mem_of_mem_erase hk)).le))
      (mul_nonneg hpg hk0)
  have hsum := Finset.sum_le_sum hT
  rw [← Finset.sum_mul] at hsum
  have hL : Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      = Rc * (Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
        + ∑ g ∈ E, (1 - p g) * a g * (Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h)) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun g _ => by ring
  rw [hL]
  have hR1 := mul_le_mul_of_nonneg_left hR0 hRc
  calc _ ≤ Rc * (Qh * H) + (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2))) * (Qh * H) := by
        linarith
    _ = _ := by ring


/-- Pointwise: the envelope integrand is below the true Δ-form integrand of the step lemma. -/
lemma pointwise {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R K : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hpos : 0 < a f) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) :
    stepEnvIntegrand (a f) (p f) K R v ≤
      Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))) := by
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := by
    intro g hg
    obtain ⟨h1, h2⟩ := ha g hg
    obtain ⟨h3, -⟩ := hp g hg
    exact ⟨h1, h2.trans (Real.exp_le_one_iff.2 (by linarith))⟩
  set E := D.erase f with hEdef
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hS
  set κf := a f / (1 - p f * a f / 2) with hκf
  have hkD : ∀ g ∈ D, 0 < 1 - p g * a g / 2 ∧ a g ≤ a g / (1 - p g * a g / 2) ∧
      0 ≤ a g / (1 - p g * a g / 2) := fun g hg =>
    kap_facts (a g) (p g) (ha1 g hg).1 (ha1 g hg).2 (hp g hg).1 (hp g hg).2
  have hKc : 0 ≤ Kc := le_trans hRc hRcK
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun g hg => (hkD g (Finset.mem_of_mem_erase hg)).2.2
  have hKr : S + Kc = K - κf := by
    have := Finset.add_sum_erase D (fun g => a g / (1 - p g * a g / 2)) hf
    rw [hK, ← this]; ring
  set Rs := ∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) with hRs
  have hRr : Rs + Rc = R - (1 - p f) * κf := by
    have := Finset.add_sum_erase D (fun g => (1 - p g) * (a g / (1 - p g * a g / 2))) hf
    rw [hR, ← this]; ring
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg fun g hg => by
    have hg' := Finset.mem_of_mem_erase hg
    exact mul_nonneg (sub_nonneg.2 (hp g hg').2) (hkD g hg').2.2
  set ab := min (a f) (S + Kc) with hab
  have hab0 : 0 ≤ ab := le_min hpos.le (by linarith)
  have hab1 : ab ≤ 1 := (min_le_left _ _).trans (ha1 f hf).2
  have hvab : 0 < 1 - v * ab := by
    have := mul_le_mul_of_nonneg_left hab1 hv0.le; linarith
  have hE : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1 := by
    intro g hg
    have hg' := Finset.mem_of_mem_erase hg
    refine ⟨(ha1 g hg').1, le_min (hmax g hg') ?_, (hp g hg').1, (hp g hg').2⟩
    have := Finset.single_le_sum (f := fun g => a g / (1 - p g * a g / 2))
      (fun k hk => (hkD k (Finset.mem_of_mem_erase hk)).2.2) hg
    have := (hkD g hg').2.1
    linarith
  obtain ⟨hlq, huq⟩ := QH_lohi E a p v Kc Rc ab hE hab1 hvab hv0.le hRc hab0
  have hQ0 : 0 ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun g hg => by
      obtain ⟨h1, h2, -, -⟩ := hE g hg
      have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0.le
      linarith)
  have hl0 : 0 ≤ min 1 ((1 - ab / 2) / (1 - v * ab)) :=
    le_min zero_le_one (div_nonneg (by linarith) hvab.le)
  have hu10 : 0 ≤ 1 / (1 - v * ab) := (one_div_pos.2 hvab).le
  have hRr0 : 0 ≤ Rs + Rc := by linarith
  -- envelope bounds (case split on the rest load)
  have hlohi : Real.exp (-(v * (S + Kc)) + (v + Real.log (1 - v * ab) / ab) * (S + Kc))
        ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
      Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
        ≤ Real.exp (-(v * (S + Kc)) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (S + Kc)) ∧
      Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
        ≤ Real.exp (-(v * (S + Kc)) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (S + Kc))
          * Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 * (ab / (1 - ab / 2)))
          * (Rs + Rc) := by
    rcases eq_or_lt_of_le (add_nonneg hS0 hKc) with h0 | h0
    · -- empty rest load
      have hKc0 : Kc = 0 := by linarith
      have hS00 : S = 0 := by linarith
      have hP1 : ∏ g ∈ E, (1 - v * a g) = 1 := by
        apply Finset.prod_eq_one
        intro g hg
        have hg' := Finset.mem_of_mem_erase hg
        have := Finset.single_le_sum (f := fun g => a g / (1 - p g * a g / 2))
          (fun k hk => (hkD k (Finset.mem_of_mem_erase hk)).2.2) hg
        have := (hkD g hg').2.1
        have := (ha1 g hg').1
        have : a g = 0 := by linarith
        rw [this]; ring
      have hQ1 : Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) = 1 := by
        rw [hP1, hKc0]; simp
      rw [hQ1, ← h0]
      simp only [mul_zero, neg_zero, add_zero, Real.exp_zero, le_refl, true_and]
      have hRr00 : Rs + Rc = 0 := by
        have hRc0 : Rc = 0 := by linarith
        have : Rs ≤ 0 := by
          have hle : Rs ≤ S := Finset.sum_le_sum fun g hg => by
            have hg' := Finset.mem_of_mem_erase hg
            have := (hkD g hg').2.2
            have := (hp g hg').1
            nlinarith
          linarith
        linarith
      have := huq
      rw [hRr00, mul_zero] at this ⊢
      exact this
    · have hab0' : 0 < ab := lt_min hpos h0
      obtain ⟨q1, q2⟩ := Q_lohi E a p v Kc ab hE hab0' hab1 hvab hv0.le hv1.le hKc
      exact ⟨q1, q2, QH_hu2 E a p v Kc Rc ab hE hab0' hab1 hvab hv0.le hv1.le hKc hRc⟩
  obtain ⟨hlo, hhi, hu2q⟩ := hlohi
  have key := pw_scalar (a f) (p f) K R v (Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
    (Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)))
    κf (S + Kc) (Rs + Rc) ab _ _ _ _ _ _ _ _ _ rfl hKr hRr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hQ0 hlo hhi hRr0 hl0 hu10 hlq huq hu2q
  refine key.trans (le_of_eq ?_)
  ring


lemma low_core (Qlo Qhi hl hu1 hu2 Rr α β : ℝ) (hQlo0 : 0 ≤ Qlo) (hQlo1 : Qlo ≤ 1)
    (hQhi0 : 0 ≤ Qhi) (hQhi1 : Qhi ≤ 1) (hl0 : 0 ≤ hl) (hl1 : hl ≤ 1) (hu0 : 0 ≤ min hu1 hu2)
    (hu8 : min hu1 hu2 ≤ 8) (hRr0 : 0 ≤ Rr) (hα2 : -2 ≤ α) (hβ1 : -1 ≤ β) :
    -(2 + 8 * Rr) ≤
      max (min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β))))
        (min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β)) := by
  have b1 : -2 ≤ min (Qlo * α) (Qhi * α) := by
    apply le_min
    · have := mul_nonneg hQlo0 (by linarith : 0 ≤ α + 2); nlinarith
    · have := mul_nonneg hQhi0 (by linarith : 0 ≤ α + 2); nlinarith
  have b2 : -8 ≤ min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) := by
    apply le_min
    · have h0 : 0 ≤ Qlo * hl := mul_nonneg hQlo0 hl0
      have h1 : Qlo * hl ≤ 1 := by
        have := mul_le_mul hQlo1 hl1 hl0 zero_le_one; linarith
      have := mul_nonneg h0 (by linarith : 0 ≤ β + 1); nlinarith
    · have h0 : 0 ≤ Qhi * min hu1 hu2 := mul_nonneg hQhi0 hu0
      have h1 : Qhi * min hu1 hu2 ≤ 8 := by
        have := mul_le_mul hQhi1 hu8 hu0 zero_le_one; linarith
      have := mul_nonneg h0 (by linarith : 0 ≤ β + 1); nlinarith
  have b3 := mul_le_mul_of_nonneg_left b2 hRr0
  exact le_trans (by linarith) (le_max_right _ _)

lemma fact_Q (v ab Kr : ℝ) (hab0 : 0 ≤ ab) (hab1 : ab ≤ 1) (hKr0 : 0 ≤ Kr) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    (0 ≤ Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr) ∧
      Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr) ≤ 1) ∧
    (0 ≤ Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) ∧
      Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) ≤ 1) := by
  have hvab' : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1
  have hvab : 0 < 1 - v * ab := by linarith
  have hvab0 : 0 ≤ v * ab := mul_nonneg hv0 hab0
  refine ⟨⟨(Real.exp_pos _).le, ?_⟩, ⟨(Real.exp_pos _).le, ?_⟩⟩
  · rw [Real.exp_le_one_iff]
    have h1 : Real.log (1 - v * ab) ≤ 0 := Real.log_nonpos hvab.le (by linarith)
    have h2 := div_nonpos_of_nonpos_of_nonneg h1 hab0
    have := mul_nonpos_of_nonpos_of_nonneg h2 hKr0
    linarith
  · rw [Real.exp_le_one_iff]
    have e1 : v * ab / 2 * (1 - v) ≤ v / 2 := by
      have := mul_le_mul_of_nonneg_right hvab' (by linarith : (0:ℝ) ≤ 1 - v)
      nlinarith
    have e2 : v ^ 2 * ab ^ 2 / 4 ≤ v / 4 := by
      have : (v * ab) * (v * ab) ≤ v * 1 := mul_le_mul (hvab'.trans hv1.le |>.trans le_rfl |> fun h => by
        exact le_trans hvab' (le_of_eq rfl)) (by linarith) hvab0 hv0
      nlinarith
    have : (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 - v) * Kr ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hKr0
    linarith

lemma exp2_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma fact_h (v ab : ℝ) (hab0 : 0 ≤ ab) (hab1 : ab ≤ 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (0 ≤ min 1 ((1 - ab / 2) / (1 - v * ab)) ∧ min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ 1) ∧
    (0 ≤ min (1 / (1 - v * ab)) (Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0
        * (ab / (1 - ab / 2)))) ∧
      min (1 / (1 - v * ab)) (Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0
        * (ab / (1 - ab / 2)))) ≤ 8) := by
  have hvab' : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1
  have hvab : 0 < 1 - v * ab := by linarith
  have hM0 := M_nonneg v ab hab0 hv0 hv1.le
  refine ⟨⟨le_min zero_le_one (div_nonneg (by linarith) hvab.le), min_le_left _ _⟩,
    ⟨le_min (one_div_pos.2 hvab).le (Real.exp_pos _).le, (min_le_right _ _).trans ?_⟩⟩
  have i1 : max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 ≤ 1 :=
    max_le (by linarith) zero_le_one
  have i2 : ab / (1 - ab / 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have i3 : 0 ≤ ab / (1 - ab / 2) := div_nonneg hab0 (by linarith)
  have i4 := mul_le_mul i1 i2 i3 zero_le_one
  exact (Real.exp_le_exp.2 (by linarith)).trans exp2_le

lemma fact_ab (a p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    -2 ≤ (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))) ∧
    -1 ≤ 1 - v * a - Real.exp (-(v * (a / (1 - p * a / 2)))) := by
  have hq : 1 / 2 ≤ 1 - p * a / 2 := by
    have := mul_le_mul hp1 ha1 ha0 zero_le_one; linarith
  set κ := a / (1 - p * a / 2)
  have hκ0 : 0 ≤ κ := div_nonneg ha0 (by linarith)
  have hκ2 : κ ≤ 2 := by
    show a / (1 - p * a / 2) ≤ 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have hE0 : 0 < Real.exp (-(v * κ)) := Real.exp_pos _
  have hE1 : Real.exp (-(v * κ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hv0 hκ0; linarith)
  constructor
  · have i1 : κ * Real.exp (-(v * κ)) ≤ 2 := by
      have := mul_le_mul hκ2 hE1 hE0.le zero_le_two; linarith
    have i3 : (1 - p) * (-2) ≤ (1 - p) * (a - κ * Real.exp (-(v * κ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · have := mul_le_mul hv1.le ha1 ha0 zero_le_one; linarith

/-- A uniform lower bound for the envelope integrand. -/
lemma low_scalar (a p K R v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2)))
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    -(2 + 8 * (R - (1 - p) * (a / (1 - p * a / 2)))) ≤ stepEnvIntegrand a p K R v := by
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ 1 := (min_le_left _ _).trans ha1
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ := fact_Q v _ _ hab0 hab1 hKr0 hv0 hv1
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := fact_h v _ hab0 hab1 hv0 hv1
  obtain ⟨e1, e2⟩ := fact_ab a p v hp0 hp1 ha0 ha1 hv0 hv1
  exact low_core _ _ _ _ _ _ _ _ q1 q2 q3 q4 h1 h2 h3 h4 hRr0 e1 e2

/-- A measurable function squeezed between a constant and a continuous function on `(0,1)`
is interval integrable. -/
lemma ii_of_bounds (f Δ : ℝ → ℝ) (C : ℝ) (hf : Measurable f) (hΔ : Continuous Δ)
    (hlo : ∀ v ∈ Set.Ioo (0 : ℝ) 1, -C ≤ f v) (hhi : ∀ v ∈ Set.Ioo (0 : ℝ) 1, f v ≤ Δ v) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hg : MeasureTheory.IntegrableOn (fun v => |C| + |Δ v|) (Set.Ioo (0 : ℝ) 1) :=
    ((by fun_prop : Continuous (fun v => |C| + |Δ v|)).continuousOn.integrableOn_Icc
      (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  refine MeasureTheory.Integrable.mono' hg hf.aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  have h1 := hlo v hv
  have h2 := hhi v hv
  rw [Real.norm_eq_abs, abs_le]
  have h3 := le_abs_self C
  have h4 := abs_nonneg C
  constructor
  · have := abs_nonneg (Δ v); linarith
  · have := le_abs_self (Δ v); linarith

end OfflineStochMatch.Attenuation.RedProof


namespace OfflineStochMatch.Attenuation.ConcProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RedProof

lemma ii_bdd (f : ℝ → ℝ) (C : ℝ) (hf : Measurable f)
    (hb : ∀ v ∈ Set.Ioo (0 : ℝ) 1, |f v| ≤ C) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hg : MeasureTheory.IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.integrableOn_const (by simp)
  refine MeasureTheory.Integrable.mono' hg hf.aestronglyMeasurable ?_
  exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => by
    rw [Real.norm_eq_abs]; exact hb v hv

lemma abs_min_mul (x y g : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |min (x * g) (y * g)| ≤ |g| := by
  rcases min_choice (x * g) (y * g) with h | h <;> rw [h, abs_mul]
  · exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg hx0]; exact hx1)
  · exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg hy0]; exact hy1)

lemma abs_min_mul2 (x y g : ℝ) (C : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ C) (hy0 : 0 ≤ y) (hy1 : y ≤ C) :
    |min (x * g) (y * g)| ≤ C * |g| := by
  rcases min_choice (x * g) (y * g) with h | h <;> rw [h, abs_mul]
  · exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hx0]; exact hx1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hy0]; exact hy1) (abs_nonneg _)

lemma B1_core (Qlo Qhi hl hu1 Rr α β : ℝ) (hQlo0 : 0 ≤ Qlo) (hQlo1 : Qlo ≤ 1)
    (hQhi0 : 0 ≤ Qhi) (hQhi1 : Qhi ≤ 1) (hl0 : 0 ≤ hl) (hl1 : hl ≤ 1) (hu11 : 1 ≤ hu1)
    (hRr0 : 0 ≤ Rr) (hα : |α| ≤ 2) (hβ : |β| ≤ 1) :
    |min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β)))|
      ≤ 2 + Rr * hu1 := by
  refine (abs_min_mul _ _ _ hQlo0 hQlo1 hQhi0 hQhi1).trans ?_
  have h1 : |min (hl * β) (hu1 * β)| ≤ hu1 * |β| :=
    abs_min_mul2 hl hu1 β hu1 hl0 (hl1.trans hu11) (by linarith) le_rfl
  have h2 : hu1 * |β| ≤ hu1 := mul_le_of_le_one_right (by linarith) hβ
  calc |α + Rr * min (hl * β) (hu1 * β)| ≤ |α| + |Rr * min (hl * β) (hu1 * β)| := abs_add_le _ _
    _ = |α| + Rr * |min (hl * β) (hu1 * β)| := by rw [abs_mul, abs_of_nonneg hRr0]
    _ ≤ 2 + Rr * hu1 := by
        have := mul_le_mul_of_nonneg_left (h1.trans h2) hRr0; linarith

lemma B2_core (Qlo Qhi hl hu Rr α β : ℝ) (hQlo0 : 0 ≤ Qlo) (hQlo1 : Qlo ≤ 1)
    (hQhi0 : 0 ≤ Qhi) (hQhi1 : Qhi ≤ 1) (hl0 : 0 ≤ hl) (hl1 : hl ≤ 1) (hu0 : 0 ≤ hu)
    (hu8 : hu ≤ 8) (hRr0 : 0 ≤ Rr) (hα : |α| ≤ 2) (hβ : |β| ≤ 1) :
    |min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * hu * β)| ≤ 2 + 8 * Rr := by
  have h1 : |min (Qlo * α) (Qhi * α)| ≤ 2 :=
    (abs_min_mul _ _ _ hQlo0 hQlo1 hQhi0 hQhi1).trans hα
  have h2 : |min (Qlo * hl * β) (Qhi * hu * β)| ≤ 8 * |β| := by
    have e1 : 0 ≤ Qlo * hl := mul_nonneg hQlo0 hl0
    have e2 : Qlo * hl ≤ 8 := by nlinarith
    have e3 : 0 ≤ Qhi * hu := mul_nonneg hQhi0 hu0
    have e4 : Qhi * hu ≤ 8 := by nlinarith
    exact abs_min_mul2 _ _ _ _ e1 e2 e3 e4
  have h3 : 8 * |β| ≤ 8 := by linarith
  calc _ ≤ |min (Qlo * α) (Qhi * α)| + |Rr * min (Qlo * hl * β) (Qhi * hu * β)| := abs_add_le _ _
    _ = |min (Qlo * α) (Qhi * α)| + Rr * |min (Qlo * hl * β) (Qhi * hu * β)| := by
        rw [abs_mul, abs_of_nonneg hRr0]
    _ ≤ 2 + 8 * Rr := by
        have := mul_le_mul_of_nonneg_left (h2.trans h3) hRr0; linarith

lemma fact_ab_abs (a p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    |(1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))| ≤ 2 ∧
    |1 - v * a - Real.exp (-(v * (a / (1 - p * a / 2))))| ≤ 1 := by
  obtain ⟨e1, e2⟩ := fact_ab a p v hp0 hp1 ha0 ha1 hv0 hv1
  have hq : 1 / 2 ≤ 1 - p * a / 2 := by
    have := mul_le_mul hp1 ha1 ha0 zero_le_one; linarith
  have hκ0 : 0 ≤ a / (1 - p * a / 2) := div_nonneg ha0 (by linarith)
  have hE0 := Real.exp_pos (-(v * (a / (1 - p * a / 2))))
  have hva : 0 ≤ v * a := mul_nonneg hv0 ha0
  constructor
  · rw [abs_le]; refine ⟨e1, ?_⟩
    have : (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))
        ≤ (1 - p) * a := mul_le_mul_of_nonneg_left (by
          have := mul_nonneg hκ0 hE0.le; linarith) (by linarith)
    have : (1 - p) * a ≤ 1 := by nlinarith
    linarith
  · rw [abs_le]; exact ⟨e2, by linarith⟩

/-- Bound on the first branch. -/
lemma B1_abs (a p K R v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2)))
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    |stepEnvB1 a p K R v| ≤ 2 + (R - (1 - p) * (a / (1 - p * a / 2))) *
      (1 / (1 - v * min a (K - a / (1 - p * a / 2)))) := by
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ 1 := (min_le_left _ _).trans ha1
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ := fact_Q v _ _ hab0 hab1 hKr0 hv0 hv1
  obtain ⟨⟨h1, h2⟩, -⟩ := fact_h v _ hab0 hab1 hv0 hv1
  obtain ⟨e1, e2⟩ := fact_ab_abs a p v hp0 hp1 ha0 ha1 hv0 hv1
  have hu1 : 1 ≤ 1 / (1 - v * min a (K - a / (1 - p * a / 2))) := by
    have hvab' : v * min a (K - a / (1 - p * a / 2)) ≤ v := mul_le_of_le_one_right hv0 hab1
    have hvab0 := mul_nonneg hv0 hab0
    rw [le_div_iff₀ (by linarith)]; linarith
  exact B1_core _ _ _ _ _ _ _ q1 q2 q3 q4 h1 h2 hu1 hRr0 e1 e2

/-- Bound on the second branch. -/
lemma B2_abs (a p K R v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2)))
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    |stepEnvB2 a p K R v| ≤ 2 + 8 * (R - (1 - p) * (a / (1 - p * a / 2))) := by
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ 1 := (min_le_left _ _).trans ha1
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ := fact_Q v _ _ hab0 hab1 hKr0 hv0 hv1
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := fact_h v _ hab0 hab1 hv0 hv1
  obtain ⟨e1, e2⟩ := fact_ab_abs a p v hp0 hp1 ha0 ha1 hv0 hv1
  exact B2_core _ _ _ _ _ _ _ q1 q2 q3 q4 h1 h2 h3 h4 hRr0 e1 e2

lemma B1_meas (a p K R : ℝ) : Measurable (fun v => stepEnvB1 a p K R v) := by
  unfold stepEnvB1; fun_prop

lemma B2_meas (a p K R : ℝ) : Measurable (fun v => stepEnvB2 a p K R v) := by
  unfold stepEnvB2; fun_prop

lemma Mix_meas (a p K R Rm : ℝ) : Measurable (fun v => stepEnvMix a p K R Rm v) := by
  unfold stepEnvMix
  refine Measurable.ite ?_ (B1_meas a p K R) (B2_meas a p K R)
  exact (measurableSet_le (f := fun v : ℝ => v * min a (K - a / (1 - p * a / 2)))
    (by fun_prop) measurable_const).inter
    (measurableSet_le (B2_meas a p K Rm) (B1_meas a p K Rm))


lemma minlin (x y α s c R0 R1 t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * min (x * (α + (R0 - c) * s)) (y * (α + (R0 - c) * s))
      + t * min (x * (α + (R1 - c) * s)) (y * (α + (R1 - c) * s))
      ≤ min (x * (α + ((1 - t) * R0 + t * R1 - c) * s)) (y * (α + ((1 - t) * R0 + t * R1 - c) * s)) := by
  have h1t : 0 ≤ 1 - t := by linarith
  apply le_min
  · have e1 := mul_le_mul_of_nonneg_left (min_le_left (x * (α + (R0 - c) * s)) (y * (α + (R0 - c) * s))) h1t
    have e2 := mul_le_mul_of_nonneg_left (min_le_left (x * (α + (R1 - c) * s)) (y * (α + (R1 - c) * s))) ht0
    have : x * (α + ((1 - t) * R0 + t * R1 - c) * s)
        = (1 - t) * (x * (α + (R0 - c) * s)) + t * (x * (α + (R1 - c) * s)) := by ring
    linarith
  · have e1 := mul_le_mul_of_nonneg_left (min_le_right (x * (α + (R0 - c) * s)) (y * (α + (R0 - c) * s))) h1t
    have e2 := mul_le_mul_of_nonneg_left (min_le_right (x * (α + (R1 - c) * s)) (y * (α + (R1 - c) * s))) ht0
    have : y * (α + ((1 - t) * R0 + t * R1 - c) * s)
        = (1 - t) * (y * (α + (R0 - c) * s)) + t * (y * (α + (R1 - c) * s)) := by ring
    linarith

lemma B1_conc (a p K R0 R1 t v : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * stepEnvB1 a p K R0 v + t * stepEnvB1 a p K R1 v
      ≤ stepEnvB1 a p K ((1 - t) * R0 + t * R1) v := by
  unfold stepEnvB1
  exact minlin _ _ _ _ _ _ _ _ (Real.exp_pos _).le (Real.exp_pos _).le ht0 ht1

lemma B2_aff (a p K R0 R1 t v : ℝ) :
    stepEnvB2 a p K ((1 - t) * R0 + t * R1) v
      = (1 - t) * stepEnvB2 a p K R0 v + t * stepEnvB2 a p K R1 v := by
  simp only [stepEnvB2]; ring

lemma Mix_conc (a p K Rm R0 R1 t v : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * stepEnvMix a p K R0 Rm v + t * stepEnvMix a p K R1 Rm v
      ≤ stepEnvMix a p K ((1 - t) * R0 + t * R1) Rm v := by
  unfold stepEnvMix
  split_ifs
  · exact B1_conc a p K R0 R1 t v ht0 ht1
  · exact (B2_aff a p K R0 R1 t v).ge

lemma B1_le (a p K R v : ℝ) : stepEnvB1 a p K R v ≤ stepEnvIntegrand a p K R v := by
  rw [stepEnvIntegrand_eq_max]; exact le_max_left _ _

lemma Mix_le (a p K R Rm v : ℝ) : stepEnvMix a p K R Rm v ≤ stepEnvIntegrand a p K R v := by
  rw [stepEnvIntegrand_eq_max]; unfold stepEnvMix
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma int_conc (f0 f1 ft : ℝ → ℝ) (t : ℝ) (h0 : IntervalIntegrable f0 MeasureTheory.volume 0 1)
    (h1 : IntervalIntegrable f1 MeasureTheory.volume 0 1)
    (hft : IntervalIntegrable ft MeasureTheory.volume 0 1)
    (hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * f0 v + t * f1 v ≤ ft v) :
    (1 - t) * (∫ v in (0 : ℝ)..1, f0 v) + t * (∫ v in (0 : ℝ)..1, f1 v) ≤ ∫ v in (0 : ℝ)..1, ft v := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) zero_le_one
    ((h0.const_mul _).add (h1.const_mul _)) hft hpt

lemma int_le (f g : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1, f v ≤ g v) :
    (∫ v in (0 : ℝ)..1, f v) ≤ ∫ v in (0 : ℝ)..1, g v :=
  intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) zero_le_one hf hg hpt

lemma intE (K X : ℝ) : (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * X))
    = (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) + X * ∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun v : ℝ => Real.exp (-(v * K))).intervalIntegrable 0 1)
    (((by fun_prop : Continuous fun v : ℝ => X * (v * Real.exp (-(v * K))))).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun v _ => by ring

lemma intVE (K X : ℝ) : (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * X))
    = (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))
      + X * ∫ v in (0 : ℝ)..1, v * (v * Real.exp (-(v * K))) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun v : ℝ => v * Real.exp (-(v * K))).intervalIntegrable 0 1)
    (((by fun_prop : Continuous fun v : ℝ => X * (v * (v * Real.exp (-(v * K)))))).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun v _ => by ring

lemma J_facts (K : ℝ) : 0 ≤ (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))) ∧
    (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))) ≤ ∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun v hv =>
      mul_nonneg hv.1 (Real.exp_pos _).le
  · exact int_le _ _ ((by fun_prop : Continuous fun v : ℝ => v * Real.exp (-(v * K))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun v : ℝ => Real.exp (-(v * K))).intervalIntegrable 0 1)
      fun v hv => mul_le_of_le_one_left (Real.exp_pos _).le hv.2.le


lemma kap_basic (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.exp (-(p / 2))) :
    a ≤ 1 ∧ 1 / 2 ≤ 1 - p * a / 2 ∧ a ≤ a / (1 - p * a / 2) ∧
      p * (a / (1 - p * a / 2)) ≤ 1 ∧ (1 - p) * (a / (1 - p * a / 2)) ≤ 1 ∧
      a * (1 - a) / (1 - p * a / 2) ^ 2 ≤ a / (1 - p * a / 2) ∧ 0 ≤ a * (1 - a) / (1 - p * a / 2) ^ 2 := by
  have ha1' : a ≤ 1 := ha1.trans (Real.exp_le_one_iff.2 (by linarith))
  have hq : 1 / 2 ≤ 1 - p * a / 2 := by
    have := mul_le_mul hp1 ha1' ha0 zero_le_one; linarith
  have hq0 : 0 < 1 - p * a / 2 := by linarith
  have hpa : p * a ≤ 2 / 3 := by
    have e1 : 1 + p / 2 ≤ Real.exp (p / 2) := by
      have := Real.add_one_le_exp (p / 2); linarith
    have e2 : a * Real.exp (p / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ha1 (Real.exp_pos (p / 2)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have e3 : a * (1 + p / 2) ≤ 1 := (mul_le_mul_of_nonneg_left e1 ha0).trans e2
    nlinarith
  refine ⟨ha1', hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hq0]; have := mul_nonneg (mul_nonneg hp0 ha0) ha0; nlinarith
  · rw [← mul_div_assoc, div_le_one hq0]; linarith
  · rw [← mul_div_assoc, div_le_one hq0]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hq0]
    have : a * (1 - a) * (1 - p * a / 2) ≤ a * (1 - p * a / 2) ^ 2 := by
      have h1 : (1 - a) ≤ 1 - p * a / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hq0.le)
      nlinarith
    linarith
  · exact div_nonneg (mul_nonneg ha0 (by linarith)) (by positivity)

lemma stepEnv_meas (a p K R : ℝ) : Measurable (fun v => stepEnvIntegrand a p K R v) := by
  unfold stepEnvIntegrand; fun_prop

lemma stepEnv_ii (a p K R C : ℝ) (h1 : ∀ v ∈ Set.Ioo (0 : ℝ) 1, |stepEnvB1 a p K R v| ≤ C)
    (h2 : ∀ v ∈ Set.Ioo (0 : ℝ) 1, |stepEnvB2 a p K R v| ≤ C) :
    IntervalIntegrable (fun v => stepEnvIntegrand a p K R v) MeasureTheory.volume 0 1 :=
  ii_bdd _ C (stepEnv_meas a p K R) fun v hv => by
    rw [stepEnvIntegrand_eq_max]
    exact (abs_max_le_max_abs_abs).trans (max_le (h1 v hv) (h2 v hv))

/-- Integrability of the first branch when `R ≤ 1`. -/
lemma B1_bound_lo (a p K X : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hKr0 : 0 ≤ K - a / (1 - p * a / 2))
    (hX0 : (1 - p) * (a / (1 - p * a / 2)) ≤ X) (hX1 : X ≤ 1) :
    ∃ C, (∀ v ∈ Set.Ioo (0 : ℝ) 1, |stepEnvB1 a p K X v| ≤ C) ∧
      (∀ v ∈ Set.Ioo (0 : ℝ) 1, |stepEnvB2 a p K X v| ≤ C) := by
  obtain ⟨ha1', -⟩ := kap_basic a p hp0 hp1 ha0 ha1
  have hRr0 : 0 ≤ X - (1 - p) * (a / (1 - p * a / 2)) := by linarith
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ a := min_le_left _ _
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  rcases lt_or_eq_of_le ha1' with ha | ha
  · refine ⟨2 + (X - (1 - p) * (a / (1 - p * a / 2))) * (1 / (1 - a))
        + 2 + 8 * (X - (1 - p) * (a / (1 - p * a / 2))), fun v hv => ?_, fun v hv => ?_⟩
    · have hb := B1_abs a p K X v hp0 hp1 ha0 ha1' hKr0 hRr0 hv.1.le hv.2
      have hvab : v * min a (K - a / (1 - p * a / 2)) ≤ a :=
        (mul_le_of_le_one_left hab0 hv.2.le).trans hab1
      have e : 1 / (1 - v * min a (K - a / (1 - p * a / 2))) ≤ 1 / (1 - a) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left e hRr0
      have := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hRr0
      linarith
    · have hb := B2_abs a p K X v hp0 hp1 ha0 ha1' hKr0 hRr0 hv.1.le hv.2
      have := mul_nonneg hRr0 (one_div_pos.2 (by linarith : (0:ℝ) < 1 - a)).le
      linarith
  · -- a = 1 forces p = 0 and the rest has no r-mass
    have hp : p = 0 := by
      have h := ha1; rw [ha] at h
      have : 0 ≤ -(p / 2) := by
        by_contra hc; push_neg at hc
        have := Real.exp_lt_one_iff.2 hc
        linarith
      linarith
    have hR : X - (1 - p) * (a / (1 - p * a / 2)) = 0 := by
      rw [hp, ha] at hX0 ⊢; norm_num at hX0 ⊢; linarith
    refine ⟨2 + 2 + 8 * 0, fun v hv => ?_, fun v hv => ?_⟩
    · have hb := B1_abs a p K X v hp0 hp1 ha0 ha1' hKr0 hRr0 hv.1.le hv.2
      rw [hR, zero_mul] at hb; linarith
    · have hb := B2_abs a p K X v hp0 hp1 ha0 ha1' hKr0 hRr0 hv.1.le hv.2
      rw [hR] at hb; linarith


lemma Mix_bound (a p K X Rref : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ X - (1 - p) * (a / (1 - p * a / 2))) :
    ∀ v ∈ Set.Ioo (0 : ℝ) 1, |stepEnvMix a p K X Rref v|
      ≤ 2 + 100 * (X - (1 - p) * (a / (1 - p * a / 2))) := by
  intro v hv
  unfold stepEnvMix
  split_ifs with h
  · have hb := B1_abs a p K X v hp0 hp1 ha0 ha1 hKr0 hRr0 hv.1.le hv.2
    have e : 1 / (1 - v * min a (K - a / (1 - p * a / 2))) ≤ 100 := by
      rw [div_le_iff₀ (by linarith [h.1])]; linarith [h.1]
    have := mul_le_mul_of_nonneg_left e hRr0
    linarith
  · have hb := B2_abs a p K X v hp0 hp1 ha0 ha1 hKr0 hRr0 hv.1.le hv.2
    have := mul_nonneg (by norm_num : (0:ℝ) ≤ 92) hRr0
    linarith

lemma inv_convex (X0 X1 t : ℝ) (hX0 : 0 < X0) (hX1 : 0 < X1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((1 - t) * X0 + t * X1) ≤ (1 - t) / X0 + t / X1 := by
  have hR : 0 < (1 - t) * X0 + t * X1 := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; simp; exact hX0
    · have := mul_pos h hX1; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hX0.le; linarith
  rw [div_add_div _ _ hX0.ne' hX1.ne', div_le_div_iff₀ hR (mul_pos hX0 hX1)]
  nlinarith [mul_nonneg (mul_nonneg ht0 (by linarith : (0:ℝ) ≤ 1 - t)) (sq_nonneg (X1 - X0))]


lemma B1_up_core (Qlo Qhi hl hu1 Rr α β : ℝ) (hQlo0 : 0 ≤ Qlo) (hQlo1 : Qlo ≤ 1)
    (hl0 : 0 ≤ hl) (hl1 : hl ≤ 1) (hRr0 : 0 ≤ Rr) (hα : |α| ≤ 2) (hβ : |β| ≤ 1) :
    min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β)))
      ≤ 2 + Rr := by
  set g := α + Rr * min (hl * β) (hu1 * β)
  have hg : g ≤ 2 + Rr := by
    have e1 : min (hl * β) (hu1 * β) ≤ 1 := (min_le_left _ _).trans (by
      have : |hl * β| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_one₀ hl1 (abs_nonneg _) hβ
      exact (le_abs_self _).trans this)
    have := mul_le_mul_of_nonneg_left e1 hRr0
    have := (le_abs_self α).trans hα
    simp only [g]; linarith
  refine (min_le_left _ _).trans ?_
  rcases le_total 0 g with h | h
  · have := mul_le_of_le_one_left h hQlo1; linarith
  · have := mul_nonpos_of_nonneg_of_nonpos hQlo0 h; linarith

lemma B1_up (a p K R v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2)))
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    stepEnvB1 a p K R v ≤ 2 + (R - (1 - p) * (a / (1 - p * a / 2))) := by
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ 1 := (min_le_left _ _).trans ha1
  obtain ⟨⟨q1, q2⟩, -⟩ := fact_Q v _ _ hab0 hab1 hKr0 hv0 hv1
  obtain ⟨⟨h1, h2⟩, -⟩ := fact_h v _ hab0 hab1 hv0 hv1
  obtain ⟨e1, e2⟩ := fact_ab_abs a p v hp0 hp1 ha0 ha1 hv0 hv1
  exact B1_up_core _ _ _ _ _ _ _ q1 q2 h1 h2 hRr0 e1 e2

lemma stepEnv_ii2 (a p K R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2))) :
    IntervalIntegrable (fun v => stepEnvIntegrand a p K R v) MeasureTheory.volume 0 1 :=
  ii_bdd _ (4 + 9 * (R - (1 - p) * (a / (1 - p * a / 2)))) (stepEnv_meas a p K R) fun v hv => by
    have hb1 := B1_up a p K R v hp0 hp1 ha0 ha1 hKr0 hRr0 hv.1.le hv.2
    have hb2 := B2_abs a p K R v hp0 hp1 ha0 ha1 hKr0 hRr0 hv.1.le hv.2
    rw [stepEnvIntegrand_eq_max, abs_le]
    rw [abs_le] at hb2
    constructor
    · have := le_max_right (stepEnvB1 a p K R v) (stepEnvB2 a p K R v); linarith
    · exact max_le (by linarith) (by linarith)

end OfflineStochMatch.Attenuation.ConcProof


namespace OfflineStochMatch.Attenuation.RkProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RedProof
  OfflineStochMatch.Attenuation.ConcProof

/-- Bernoulli lower bound for the lower survival envelope. -/
lemma Qlo_ge (v ab Kr : ℝ) (hab0 : 0 ≤ ab) (habK : ab ≤ Kr) (hab1 : ab ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    1 - v * Kr ≤ Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr) := by
  rcases eq_or_lt_of_le hab0 with h | h
  · rw [← h]; simp
    have : 0 ≤ Kr := h ▸ habK
    have := mul_nonneg hv0 this
    have := Real.add_one_le_exp 0
    linarith [Real.exp_zero]
  · have hvab' : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1
    have hpos : 0 < 1 - v * ab := by linarith
    have he : -(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr
        = Real.log (1 - v * ab) * (Kr / ab) := by field_simp; ring
    rw [he, ← Real.rpow_def_of_pos hpos]
    have hb := one_add_mul_self_le_rpow_one_add (s := -(v * ab)) (by nlinarith)
      (p := Kr / ab) ((le_div_iff₀ h).2 (by linarith))
    have e : 1 + Kr / ab * -(v * ab) = 1 - v * Kr := by field_simp; ring
    rw [e] at hb
    have e2 : (1 + -(v * ab)) = 1 - v * ab := by ring
    rw [e2] at hb
    exact hb

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have := (le_abs_self _).trans h
  linarith

/-- Upper bound for the upper survival envelope. -/
lemma Qhi_le (v ab Kr : ℝ) (hab0 : 0 ≤ ab) (hab1 : ab ≤ 1) (hKr0 : 0 ≤ Kr) (hKr1 : Kr ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr)
      ≤ 1 - v * Kr + (v * Kr) ^ 2 + 2 * ((v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) := by
  set M := v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 with hM
  have hM0 : 0 ≤ M := M_nonneg v ab hab0 hv0 hv1
  have hM1 : M ≤ 1 := by
    have e1 : v * ab / 2 * (1 - v) ≤ 1 / 2 := by
      have := mul_le_one₀ hv1 hab0 hab1
      have := mul_le_one₀ this (by linarith) (by linarith : 1 - v ≤ 1)
      nlinarith [mul_nonneg (mul_nonneg hv0 hab0) (by linarith : (0:ℝ) ≤ 1 - v)]
    have e2 : v ^ 2 * ab ^ 2 / 4 ≤ 1 / 4 := by
      have := pow_le_one₀ hv0 hv1 (n := 2)
      have := pow_le_one₀ hab0 hab1 (n := 2)
      have := mul_le_one₀ ‹v ^ 2 ≤ 1› (by positivity) this
      linarith
    linarith
  have hMK0 : 0 ≤ M * Kr := mul_nonneg hM0 hKr0
  have hMK1 : M * Kr ≤ 1 := mul_le_one₀ hM1 hKr0 hKr1
  have hvK0 : 0 ≤ v * Kr := mul_nonneg hv0 hKr0
  have hvK1 : v * Kr ≤ 1 := mul_le_one₀ hv1 hKr0 hKr1
  rw [Real.exp_add]
  have h1 : Real.exp (-(v * Kr)) ≤ 1 - v * Kr + (v * Kr) ^ 2 := by
    have := exp_le_quad (-(v * Kr)) (by rw [abs_neg, abs_of_nonneg hvK0]; exact hvK1)
    nlinarith
  have h2 : Real.exp (M * Kr) ≤ 1 + 2 * (M * Kr) := by
    have := exp_le_quad (M * Kr) (by rw [abs_of_nonneg hMK0]; exact hMK1)
    nlinarith
  have h3 : Real.exp (-(v * Kr)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.exp_pos (-(v * Kr))
  calc Real.exp (-(v * Kr)) * Real.exp (M * Kr)
      ≤ Real.exp (-(v * Kr)) * (1 + 2 * (M * Kr)) := mul_le_mul_of_nonneg_left h2 h4.le
    _ = Real.exp (-(v * Kr)) + Real.exp (-(v * Kr)) * (2 * (M * Kr)) := by ring
    _ ≤ (1 - v * Kr + (v * Kr) ^ 2) + 1 * (2 * (M * Kr)) := by
        gcongr
    _ = _ := by ring


lemma exp_neg_le_quad (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos y)]
  have h2 : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]

/-- `α ≥ 0` once `v ≥ p/2`. -/
lemma alpha_nonneg (a p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hv : p / 2 ≤ v) :
    0 ≤ (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))) := by
  obtain ⟨ha1', hq, hak, hpk, hrk, -, -⟩ := kap_basic a p hp0 hp1 ha0 ha1
  set κ := a / (1 - p * a / 2) with hκ
  have hκq : κ * (1 - p * a / 2) = a := div_mul_cancel₀ _ (by linarith)
  have hκ0 : 0 ≤ κ := le_trans ha0 hak
  have hκ2 : κ ≤ 2 * a := by nlinarith
  have hy0 : 0 ≤ p * κ / 2 := by positivity
  have e1 : Real.exp (-(v * κ)) ≤ Real.exp (-(p * κ / 2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 := exp_neg_le_quad (p * κ / 2) hy0
  have e3 : κ * (1 - p * κ / 2 + (p * κ / 2) ^ 2 / 2) ≤ a := by
    have : κ * (1 - p * κ / 2 + (p * κ / 2) ^ 2 / 2) - a = p ^ 2 * κ ^ 2 / 8 * (κ - 2 * a) := by
      linear_combination (1 - p * κ / 2) * hκq
    have : p ^ 2 * κ ^ 2 / 8 * (κ - 2 * a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have e4 : κ * Real.exp (-(v * κ)) ≤ a :=
    (mul_le_mul_of_nonneg_left (e1.trans e2) hκ0).trans e3
  exact mul_nonneg (by linarith) (by linarith)


lemma rk_core (Qlo Qhi α L E Ea c : ℝ) (hL : L ≤ Qlo) (hlohi : Qlo ≤ Qhi) (hU : Qhi ≤ L + E)
    (hE0 : 0 ≤ E) (hEa : E ≤ Ea) (hα : -c ≤ α) (hc : 0 ≤ c) :
    L * α - Ea * c ≤ min (Qlo * α) (Qhi * α) := by
  have hEc : E * c ≤ Ea * c := mul_le_mul_of_nonneg_right hEa hc
  rcases le_total 0 α with h | h
  · have h1 := mul_le_mul_of_nonneg_right hL h
    have h2 := mul_le_mul_of_nonneg_right (hL.trans hlohi) h
    have := mul_nonneg (hE0.trans hEa) hc
    exact le_min (by linarith) (by linarith)
  · have h1 := mul_le_mul_of_nonpos_right (hlohi.trans hU) h
    have h2 := mul_le_mul_of_nonpos_right hU h
    have h3 : 0 ≤ E * (α + c) := mul_nonneg hE0 (by linarith)
    exact le_min (by nlinarith) (by nlinarith)

lemma rk_core2 (Qlo Qhi α L : ℝ) (hL : L ≤ Qlo) (hlohi : Qlo ≤ Qhi) (h : 0 ≤ α) :
    L * α ≤ min (Qlo * α) (Qhi * α) :=
  le_min (mul_le_mul_of_nonneg_right hL h) (mul_le_mul_of_nonneg_right (hL.trans hlohi) h)

/-- Envelope facts at the endpoint `R = (1 - p) κ`. -/
lemma rk_facts (a p K v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 < a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hK0 : a / (1 - p * a / 2) ≤ K)
    (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    let κ := a / (1 - p * a / 2)
    let Kr := K - κ
    let ab := min a Kr
    (1 - v * Kr ≤ Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr)) ∧
    (Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr)
      ≤ Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr)) ∧
    (Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr)
      ≤ (1 - v * Kr) + ((v * Kr) ^ 2 + 2 * ((v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr))) ∧
    0 ≤ (v * Kr) ^ 2 + 2 * ((v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) ∧
    (v * Kr) ^ 2 + 2 * ((v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr)
      ≤ (v * Kr) ^ 2 + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * Kr) ∧
    -((1 - p) * (κ - a)) ≤ (1 - p) * (a - κ * Real.exp (-(v * κ))) ∧
    0 ≤ (1 - p) * (κ - a) := by
  intro κ Kr ab
  obtain ⟨ha1', hq, hak, hpk, hrk, -, -⟩ := kap_basic a p hp0 hp1 ha0.le ha1
  have hKr0 : 0 ≤ Kr := by simp only [Kr, κ]; linarith
  have hKr1 : Kr ≤ 1 := by
    simp only [Kr, κ]
    have : (1 - p) * (a / (1 - p * a / 2)) + p * (a / (1 - p * a / 2)) = a / (1 - p * a / 2) := by ring
    have : 0 ≤ p * (a / (1 - p * a / 2)) := mul_nonneg hp0 (le_trans ha0.le hak)
    linarith
  have hab0 : 0 ≤ ab := le_min ha0.le hKr0
  have habK : ab ≤ Kr := min_le_right _ _
  have haba : ab ≤ a := min_le_left _ _
  have hab1 : ab ≤ 1 := haba.trans ha1'
  have hM0 := M_nonneg v ab hab0 hv0 hv1.le
  have hvK : 0 ≤ v * Kr := mul_nonneg hv0 hKr0
  refine ⟨Qlo_ge v ab Kr hab0 habK hab1 hv0 hv1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hKr0 with h | h
    · rw [← h]; simp
    · have hab0' : 0 < ab := lt_min ha0 h
      have := m_nonpos v ab hab0' (by
        have : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1; linarith)
      exact Real.exp_le_exp.2 (by nlinarith)
  · have := Qhi_le v ab Kr hab0 hab1 hKr0 hKr1 hv0 hv1.le
    linarith
  · positivity
  · have e1 : v * ab / 2 * (1 - v) ≤ v * a / 2 * (1 - v) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have e2 : v ^ 2 * ab ^ 2 / 4 ≤ v ^ 2 * a ^ 2 / 4 := by
      have := pow_le_pow_left₀ hab0 haba 2
      nlinarith [sq_nonneg v]
    have := mul_le_mul_of_nonneg_right (add_le_add e1 e2) hKr0
    linarith
  · have hκ0 : 0 ≤ κ := le_trans ha0.le hak
    have : κ * Real.exp (-(v * κ)) ≤ κ :=
      mul_le_of_le_one_right hκ0 (Real.exp_le_one_iff.2 (by nlinarith))
    have := mul_le_mul_of_nonneg_left (by linarith : a - κ ≤ a - κ * Real.exp (-(v * κ)))
      (by linarith : (0:ℝ) ≤ 1 - p)
    linarith
  · exact mul_nonneg (by linarith) (by simp only [κ]; linarith)


lemma pw_rk (a p K v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 < a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hK0 : a / (1 - p * a / 2) ≤ K)
    (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (1 - v * (K - a / (1 - p * a / 2))) *
        ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))))
      - ((v * (K - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a))
      ≤ stepEnvB1 a p K ((1 - p) * (a / (1 - p * a / 2))) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rk_facts a p K v hp0 hp1 ha0 ha1 hK0 hK1 hv0 hv1
  unfold stepEnvB1
  simp only [sub_self, zero_mul, add_zero]
  exact rk_core _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7

lemma pw_rk2 (a p K v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 < a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hK0 : a / (1 - p * a / 2) ≤ K)
    (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) (hv0 : p / 2 ≤ v) (hv1 : v < 1) :
    (1 - v * (K - a / (1 - p * a / 2))) *
        ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))))
      ≤ stepEnvB1 a p K ((1 - p) * (a / (1 - p * a / 2))) v := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := rk_facts a p K v hp0 hp1 ha0 ha1 hK0 hK1
    (le_trans (by positivity) hv0) hv1
  have hα := alpha_nonneg a p v hp0 hp1 ha0.le ha1 hv0
  unfold stepEnvB1
  simp only [sub_self, zero_mul, add_zero]
  exact rk_core2 _ _ _ _ h1 h2 hα

end OfflineStochMatch.Attenuation.RkProof


namespace OfflineStochMatch.Attenuation.RkProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RedProof
  OfflineStochMatch.Attenuation.ConcProof

/-- Integral comparison at the endpoint `R = (1 - p) κ`. -/
lemma int_rk (a p K : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 < a)
    (ha1 : a ≤ Real.exp (-(p / 2))) (hK0 : a / (1 - p * a / 2) ≤ K)
    (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) :
    (∫ v in (0 : ℝ)..1, (1 - v * (K - a / (1 - p * a / 2))) *
          ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a)))
      ≤ ∫ v in (0 : ℝ)..1, stepEnvB1 a p K ((1 - p) * (a / (1 - p * a / 2))) v := by
  obtain ⟨ha1', hq, hak, hpk, hrk, -, -⟩ := kap_basic a p hp0 hp1 ha0.le ha1
  have hKr0 : 0 ≤ K - a / (1 - p * a / 2) := by linarith
  obtain ⟨C, hC1, -⟩ := B1_bound_lo a p K ((1 - p) * (a / (1 - p * a / 2))) hp0 hp1 ha0.le ha1
    hKr0 le_rfl hrk
  have hB := ii_bdd _ C (B1_meas a p K _) hC1
  have hp2 : 0 ≤ p / 2 := by positivity
  have hp21 : p / 2 ≤ 1 := by linarith
  have hB1 : IntervalIntegrable (fun v => stepEnvB1 a p K ((1 - p) * (a / (1 - p * a / 2))) v)
      MeasureTheory.volume 0 (p / 2) :=
    hB.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc_of_le hp2 hp21))
  have hB2 : IntervalIntegrable (fun v => stepEnvB1 a p K ((1 - p) * (a / (1 - p * a / 2))) v)
      MeasureTheory.volume (p / 2) 1 :=
    hB.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hp2 hp21) (Set.right_mem_uIcc))
  have hfc : Continuous fun v : ℝ => (1 - v * (K - a / (1 - p * a / 2))) *
          ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))) := by
    fun_prop
  have hec : Continuous fun v : ℝ => ((v * (K - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals hB1 hB2,
    ← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 (p / 2))
      (hfc.intervalIntegrable (p / 2) 1)]
  have i1 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hp2
    ((hfc.intervalIntegrable 0 (p / 2)).sub (hec.intervalIntegrable 0 (p / 2))) hB1
    (fun v hv => pw_rk a p K v hp0 hp1 ha0 ha1 hK0 hK1 hv.1.le (by linarith [hv.2]))
  have i2 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hp21
    (hfc.intervalIntegrable (p / 2) 1) hB2
    (fun v hv => pw_rk2 a p K v hp0 hp1 ha0 ha1 hK0 hK1 hv.1.le hv.2)
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable 0 (p / 2))
    (hec.intervalIntegrable 0 (p / 2))] at i1
  linarith

end OfflineStochMatch.Attenuation.RkProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RkProof

theorem solution (a p K R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hRr : (1 - p) * (a / (1 - p * a / 2)) ≤ R) (hKR : R + p * (a / (1 - p * a / 2)) ≤ K)
    (hbud : K - R ≤ 1) (hR1 : R ≤ 1)
    (hend : R = (1 - p) * (a / (1 - p * a / 2)) ∨ R = K - 1 ∨ R = 1 ∨
      R + p * (a / (1 - p * a / 2)) = K) :
    0 ≤ (∫ v in (0 : ℝ)..1, stepEnvB1 a p K R v)
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * R))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * R))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  rcases hend with h | h3
  · subst h
    have hk : (1 - p) * (a / (1 - p * a / 2)) + p * (a / (1 - p * a / 2))
        = a / (1 - p * a / 2) := by ring
    have hK0 : a / (1 - p * a / 2) ≤ K := by linarith
    have hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2)) := by linarith
    have child := side_lc_two_step_env_rk a p K hp0 hp1 ha0 ha1 hK0 hK1
    have hi := int_rk a p K hp0 hp1 (by linarith) ha1 hK0 hK1
    linarith
  · exact side_lc_two_step_env_lo3 a p K R hp0 hp1 ha0 ha1 hRr hKR hbud hR1 h3

