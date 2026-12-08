-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_never_resamples_zero_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:14:47.698893+00:00
-- url     : https://prove2.me/submissions/c315a98f-c0a9-448f-9290-f9e1e22bc066

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pz_rateE_top (x : Fin M) (u : ℝ) (hu : 0 < u) : rateE Fam x u 0 = ⊤ := by
  unfold rateE
  rw [pf_rateI_top_θ Fam hFam x u 0 le_rfl hu.ne']
  rfl

lemma pz_rateE_zero (x : Fin M) : rateE Fam x 0 0 = 0 := by
  unfold rateE rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (lt_irrefl 0)]
  simp [lintegral_dirac' _ (by fun_prop : Measurable fun ω : ℝ => ENNReal.ofReal (Real.exp (0 * id ω)))]

lemma pz_rateE_pos (x : Fin M) (t : ℝ) (ht : 0 < t) : rateE Fam x 0 t ≠ 0 := by
  unfold rateE
  rw [pf_rateI_zero Fam hFam x t ht]
  intro h
  rw [EReal.toENNReal_eq_zero_iff] at h
  have : t ≤ 0 := by exact_mod_cast h
  linarith

end family

lemma bz_root_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b z : Fin M) (hb : 0 < θ b) (hz : θ z = 0) : 0 ≤ root Fam N θ b z := by
  classical
  unfold root
  split_ifs with h
  · have hm' : h.choose ∈ uIcc (θ b) (θ z) := h.choose_spec.1
    generalize h.choose = r at hm' ⊢
    rw [hz, uIcc_of_ge hb.le] at hm'
    exact hm'.1
  · exact hb.le

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b z y : Fin M) (hargmax : argmaxSet θ = {b})
    (hθb : 0 < θ b) (hzb : z ≠ b) (hθz : θ z = 0) (hNz : 0 < N z)
    (hyb : y ≠ b) (hy : gammaRate Fam N θ b y ≠ ⊤) (c : Fin M) (hc : BOLDChoice Fam N θ c) :
    c ≠ z := by
  intro hcz
  subst hcz
  obtain ⟨h1, h2⟩ := hc.2 b hargmax
  by_cases hΔ : 1 < balanceSum Fam N θ b
  · exact hzb (h1 hΔ)
  obtain ⟨-, hmin⟩ := h2 hΔ
  have hfin : gammaRate Fam N θ b c ≠ ⊤ := ne_top_of_le_ne_top hy (hmin y hyb)
  have hr := bz_root_nonneg Fam N θ b c hθb hθz
  rcases hr.lt_or_eq with hr | hr
  · apply hfin
    unfold gammaRate
    rw [hθz, pz_rateE_top Fam hFam c _ hr, ENNReal.mul_top (by exact_mod_cast hNz.ne')]
    exact add_top _
  · apply hΔ
    have hterm : rateE Fam b (root Fam N θ b c) (θ b) / rateE Fam c (root Fam N θ b c) (θ c) = ⊤ := by
      rw [← hr, hθz, pz_rateE_zero Fam hFam c]
      exact ENNReal.div_zero (pz_rateE_pos Fam hFam b (θ b) hθb)
    have hle : rateE Fam b (root Fam N θ b c) (θ b) / rateE Fam c (root Fam N θ b c) (θ c) ≤
        balanceSum Fam N θ b := by
      unfold balanceSum
      exact Finset.single_le_sum
        (f := fun x => rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x))
        (fun _ _ => bot_le) (Finset.mem_erase.2 ⟨hzb, Finset.mem_univ _⟩)
    rw [hterm, top_le_iff] at hle
    rw [hle]; exact ENNReal.one_lt_top
