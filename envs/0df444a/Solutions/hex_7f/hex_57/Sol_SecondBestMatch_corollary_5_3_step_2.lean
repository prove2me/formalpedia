-- Prove2me | solution 1 for SecondBestMatch.corollary_5_3_step_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:48.343921+00:00
-- url     : https://prove2.me/submissions/75b753f9-f9fb-4005-9c6a-3d0848e0971f

import Mathlib
import Definitions.hex_e7.hex_9c.Def_SecondBestMatch_gCoeff

open Set Filter Topology

namespace SecondBestMatch.C53Aux

theorem contDiffAt_Gamma {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 Real.Gamma x := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs => by
    refine (Complex.differentiableAt_Gamma s (fun m h => ?_)).differentiableWithinAt
    have h2 : s.re = -(m : ℝ) := by rw [h]; simp
    simp only [mem_setOf_eq] at hs
    linarith [m.cast_nonneg (α := ℝ)]
  have hc : ContDiffAt ℂ 1 Complex.Gamma (x : ℂ) :=
    (hd.contDiffOn hopen).contDiffAt (hopen.mem_nhds (by simpa using hx))
  have := hc.real_of_complex
  have e : Real.Gamma = fun y : ℝ => (Complex.Gamma (y : ℂ)).re := by
    funext y; simp [Complex.Gamma_ofReal]
  rw [e]; exact this

theorem betaFn_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaFn a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hB : Complex.betaIntegral a b = (betaFn a b : ℂ) := by
    unfold Complex.betaIntegral betaFn
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
    push_cast
    ring_nf
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  have hpos : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  rw [h]
  field_simp

/-- `χ(z) = Γ(1+2z) / (2 Γ(1+z)²)`. -/
noncomputable def chi (z : ℝ) : ℝ := Real.Gamma (1 + 2 * z) / (2 * Real.Gamma (1 + z) ^ 2)

theorem gCoeff_eq {α : ℝ} (hα : -1 < α) : gCoeff α = chi (1 / (1 + α)) := by
  have h1 : 0 < 1 + α := by linarith
  set z := 1 / (1 + α) with hz
  have hz0 : 0 < z := by positivity
  have hα' : 1 + α = 1 / z := by rw [hz]; field_simp
  unfold gCoeff chi
  rw [← hz, betaFn_eq hz0 hz0, hα']
  have e1 : (1 : ℝ) + 2 * z = 2 * z + 1 := by ring
  have e2 : (1 : ℝ) + z = z + 1 := by ring
  rw [e1, e2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one hz0.ne', show z + z = 2 * z by ring]
  have g1 := Real.Gamma_pos_of_pos hz0
  have g2 := Real.Gamma_pos_of_pos (show 0 < 2 * z by positivity)
  field_simp

theorem chi_pos {z : ℝ} (hz : -1 / 2 < z) : 0 < chi z := by
  unfold chi
  have := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * z by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < 1 + z by linarith)
  positivity

theorem contDiffAt_chi {z : ℝ} (hz : -1 / 2 < z) : ContDiffAt ℝ 1 chi z := by
  unfold chi
  have l1 : ContDiffAt ℝ 1 (fun z : ℝ => 1 + 2 * z) z := by fun_prop
  have l2 : ContDiffAt ℝ 1 (fun z : ℝ => 1 + z) z := by fun_prop
  have h1 : ContDiffAt ℝ 1 (fun z : ℝ => Real.Gamma (1 + 2 * z)) z :=
    ContDiffAt.comp (g := Real.Gamma) (f := fun z : ℝ => 1 + 2 * z) z
      (contDiffAt_Gamma (show 0 < 1 + 2 * z by linarith)) l1
  have h2 : ContDiffAt ℝ 1 (fun z : ℝ => Real.Gamma (1 + z)) z :=
    ContDiffAt.comp (g := Real.Gamma) (f := fun z : ℝ => 1 + z) z
      (contDiffAt_Gamma (show 0 < 1 + z by linarith)) l2
  have := Real.Gamma_pos_of_pos (show 0 < 1 + z by linarith)
  exact h1.div (contDiffAt_const.mul (h2.pow 2)) (by positivity)

theorem chi_zero : chi 0 = 1 / 2 := by simp [chi]

theorem hasDerivAt_Gamma {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.Gamma (deriv Real.Gamma y) y :=
  (Real.differentiableAt_Gamma (fun m h => by linarith [m.cast_nonneg (α := ℝ)])).hasDerivAt

theorem hasDerivAt_chi_formula {z : ℝ} (hz : -1 / 2 < z) :
    HasDerivAt chi
      ((deriv Real.Gamma (1 + 2 * z) * 2 * (2 * Real.Gamma (1 + z) ^ 2) -
        Real.Gamma (1 + 2 * z) * (2 * (2 * Real.Gamma (1 + z) * deriv Real.Gamma (1 + z)))) /
        (2 * Real.Gamma (1 + z) ^ 2) ^ 2) z := by
  have lA : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).const_add 1
  have lB : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℝ)
  have hA : HasDerivAt (fun z : ℝ => Real.Gamma (1 + 2 * z)) (deriv Real.Gamma (1 + 2 * z) * 2) z :=
    HasDerivAt.comp (h₂ := Real.Gamma) z (hasDerivAt_Gamma (show 0 < 1 + 2 * z by linarith)) lA
  have hB0 : HasDerivAt (fun z : ℝ => Real.Gamma (1 + z)) (deriv Real.Gamma (1 + z) * 1) z :=
    HasDerivAt.comp (h₂ := Real.Gamma) z (hasDerivAt_Gamma (show 0 < 1 + z by linarith)) lB
  have hB : HasDerivAt (fun z : ℝ => Real.Gamma (1 + z)) (deriv Real.Gamma (1 + z)) z := by
    simpa using hB0
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 + z by linarith)
  have hD : HasDerivAt (fun z : ℝ => 2 * Real.Gamma (1 + z) ^ 2)
      (2 * (2 * Real.Gamma (1 + z) * deriv Real.Gamma (1 + z))) z := by
    refine ((hB.fun_pow 2).const_mul (2 : ℝ)).congr_deriv ?_
    norm_num
  exact hA.div hD (by positivity)

theorem deriv_chi_zero : deriv chi 0 = 0 := by
  rw [(hasDerivAt_chi_formula (by norm_num : (-1 / 2 : ℝ) < 0)).deriv]
  simp
  try ring

theorem deriv_Gamma_three : deriv Real.Gamma 3 = 1 + 2 * deriv Real.Gamma 2 := by
  have h1 : HasDerivAt (fun x : ℝ => Real.Gamma (x + 1)) (deriv Real.Gamma 3) 2 := by
    have := HasDerivAt.comp (h₂ := Real.Gamma) (2 : ℝ) (hasDerivAt_Gamma (show (0 : ℝ) < 2 + 1 by norm_num))
      ((hasDerivAt_id (2 : ℝ)).add_const 1)
    norm_num at this ⊢
    exact this
  have h2 : HasDerivAt (fun x : ℝ => x * Real.Gamma x) (1 * Real.Gamma 2 + 2 * deriv Real.Gamma 2) 2 :=
    (hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_Gamma (by norm_num))
  have heq : (fun x : ℝ => Real.Gamma (x + 1)) =ᶠ[𝓝 2] (fun x : ℝ => x * Real.Gamma x) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 2 by norm_num)] with x hx
    exact Real.Gamma_add_one hx.ne'
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this, Real.Gamma_two]
  ring

theorem deriv_chi_one : deriv chi 1 = 1 := by
  rw [(hasDerivAt_chi_formula (by norm_num : (-1 / 2 : ℝ) < 1)).deriv]
  have e3 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
  have e2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e3, e2, deriv_Gamma_three, Real.Gamma_two]
  have : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  rw [this]
  ring

end SecondBestMatch.C53Aux

open Set Filter Topology Real

namespace SecondBestMatch.C53Aux

noncomputable def uTerm (m : ℕ) (z : ℝ) : ℝ := Real.log (z + 1 + m) - Real.log (z + 1 / 2 + m)

theorem hasDerivAt_uTerm (m : ℕ) {z : ℝ} (hz : -1 / 2 < z) :
    HasDerivAt (uTerm m) (1 / (z + 1 + m) - 1 / (z + 1 / 2 + m)) z := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h1 : 0 < z + 1 + m := by linarith
  have h2 : 0 < z + 1 / 2 + m := by linarith
  have a : HasDerivAt (fun y : ℝ => Real.log (y + 1 + m)) (1 / (z + 1 + m)) z :=
    (((hasDerivAt_id' z).add_const 1).add_const (m : ℝ)).log h1.ne'
  have b : HasDerivAt (fun y : ℝ => Real.log (y + 1 / 2 + m)) (1 / (z + 1 / 2 + m)) z :=
    (((hasDerivAt_id' z).add_const (1 / 2)).add_const (m : ℝ)).log h2.ne'
  exact a.sub b

theorem uTerm_strictConvex (m : ℕ) : StrictConvexOn ℝ (Ioi (-1 / 2)) (uTerm m) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hder : ∀ z ∈ Ioi (-1 / 2 : ℝ), deriv (uTerm m) z = -(1 / 2) / ((z + 1 + m) * (z + 1 / 2 + m)) := by
    intro z hz
    simp only [mem_Ioi] at hz
    have h1 : 0 < z + 1 + m := by linarith
    have h2 : 0 < z + 1 / 2 + m := by linarith
    rw [(hasDerivAt_uTerm m hz).deriv, div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
  · intro z hz
    exact (hasDerivAt_uTerm m hz).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [hder x hx, hder y hy]
    simp only [mem_Ioi] at hx hy
    have ha : 0 < (x + 1 + m) * (x + 1 / 2 + m) := by
      have : 0 < x + 1 + m := by linarith
      have : 0 < x + 1 / 2 + m := by linarith
      positivity
    have hab : (x + 1 + m) * (x + 1 / 2 + m) < (y + 1 + m) * (y + 1 / 2 + m) := by
      have : 0 < x + 1 / 2 + m := by linarith
      nlinarith
    have := div_lt_div_of_pos_left (show (0 : ℝ) < 1 / 2 by norm_num) ha hab
    rw [neg_div, neg_div]
    linarith

theorem convexOn_of_tendsto {D : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hD : Convex ℝ D)
    (hF : ∀ n, ConvexOn ℝ D (F n))
    (hlim : ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hlim _ (hD hx hy ha hb hab)
  have h2 := ((hlim x hx).const_smul a).add ((hlim y hy).const_smul b)
  exact le_of_tendsto_of_tendsto' h1 h2 (fun n => (hF n).2 hx hy ha hb hab)

theorem sum_uTerm_convex (n : ℕ) :
    ConvexOn ℝ (Ioi (-1 / 2)) (fun z => ∑ m ∈ Finset.range n, uTerm (m + 1) z) := by
  induction n with
  | zero => simpa using convexOn_const (0 : ℝ) (convex_Ioi (-1 / 2 : ℝ))
  | succ k ih =>
    exact (ih.add (uTerm_strictConvex (k + 1)).convexOn).congr
      (fun z _ => by simp [Finset.sum_range_succ])

/-- `z ↦ log Γ(z + 1/2) - log Γ(z + 1)` is strictly convex on `(-1/2, ∞)`. -/
theorem logGammaRatio_strictConvex :
    StrictConvexOn ℝ (Ioi (-1 / 2))
      (fun z => Real.log (Real.Gamma (z + 1 / 2)) - Real.log (Real.Gamma (z + 1))) := by
  set H := fun z : ℝ => Real.log (Real.Gamma (z + 1 / 2)) - Real.log (Real.Gamma (z + 1))
  have hK : ConvexOn ℝ (Ioi (-1 / 2)) (fun z => H z - uTerm 0 z) := by
    refine convexOn_of_tendsto (convex_Ioi _)
      (F := fun n z => -(1 / 2) * Real.log n + ∑ m ∈ Finset.range n, uTerm (m + 1) z)
      (fun n => (convexOn_const _ (convex_Ioi _)).add (sum_uTerm_convex n)) ?_
    intro z hz
    simp only [mem_Ioi] at hz
    have t1 := Real.BohrMollerup.tendsto_log_gamma (show 0 < z + 1 / 2 by linarith)
    have t2 := Real.BohrMollerup.tendsto_log_gamma (show 0 < z + 1 by linarith)
    have := (t1.sub t2).sub_const (uTerm 0 z)
    refine this.congr (fun n => ?_)
    have hs : ∑ m ∈ Finset.range (n + 1), uTerm m z =
        ∑ m ∈ Finset.range n, uTerm (m + 1) z + uTerm 0 z := Finset.sum_range_succ' _ _
    simp only [Real.BohrMollerup.logGammaSeq]
    simp only [uTerm] at hs ⊢
    rw [Finset.sum_sub_distrib] at hs
    linarith
  have := (uTerm_strictConvex 0).add_convexOn hK
  refine this.congr (fun z _ => ?_)
  simp

end SecondBestMatch.C53Aux

namespace SecondBestMatch.C53Aux

open Set Filter Topology Real

noncomputable def ell (z : ℝ) : ℝ := Real.log (chi z)

theorem chi_dup {z : ℝ} (hz : -1 / 2 < z) :
    chi z = Real.Gamma (z + 1 / 2) / Real.Gamma (z + 1) * (2 : ℝ) ^ (2 * z) / (2 * √π) := by
  have hd := Real.Gamma_mul_Gamma_add_half (z + 1 / 2)
  rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring, show 1 - 2 * (z + 1 / 2) = -(2 * z) by ring,
    show 2 * (z + 1 / 2) = 1 + 2 * z by ring, Real.rpow_neg zero_le_two] at hd
  have g1 := Real.Gamma_pos_of_pos (show 0 < z + 1 by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < z + 1 / 2 by linarith)
  have hp : 0 < (2 : ℝ) ^ (2 * z) := Real.rpow_pos_of_pos two_pos _
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hG : Real.Gamma (1 + 2 * z) = Real.Gamma (z + 1 / 2) * Real.Gamma (z + 1) * (2 : ℝ) ^ (2 * z) / √π := by
    field_simp at hd ⊢
    linarith
  unfold chi
  rw [hG, show (1 : ℝ) + z = z + 1 by ring]
  field_simp

theorem ell_eq {z : ℝ} (hz : -1 / 2 < z) :
    ell z = (Real.log (Real.Gamma (z + 1 / 2)) - Real.log (Real.Gamma (z + 1))) +
      ((2 * Real.log 2) * z - Real.log (2 * √π)) := by
  have g1 := Real.Gamma_pos_of_pos (show 0 < z + 1 by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < z + 1 / 2 by linarith)
  have hp : 0 < (2 : ℝ) ^ (2 * z) := Real.rpow_pos_of_pos two_pos _
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  unfold ell
  rw [chi_dup hz, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hp.ne',
    Real.log_div g2.ne' g1.ne', Real.log_rpow two_pos]
  ring

theorem affine_convex (c d : ℝ) : ConvexOn ℝ (Ioi (-1 / 2 : ℝ)) (fun z => c * z - d) := by
  refine ⟨convex_Ioi _, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination d * hab

theorem ell_strictConvex : StrictConvexOn ℝ (Ioi (-1 / 2)) ell := by
  refine (logGammaRatio_strictConvex.add_convexOn (affine_convex (2 * Real.log 2) (Real.log (2 * √π)))).congr ?_
  intro z hz
  simp only [mem_Ioi] at hz
  rw [ell_eq hz]
  rfl

theorem hasDerivAt_ell {z : ℝ} (hz : -1 / 2 < z) : HasDerivAt ell (deriv chi z / chi z) z :=
  ((contDiffAt_chi hz).differentiableAt (by norm_num)).hasDerivAt.log (chi_pos hz).ne'

theorem deriv_ell_strictMono : StrictMonoOn (deriv ell) (Ioi (-1 / 2)) :=
  ell_strictConvex.strictMonoOn_deriv (fun x hx => (hasDerivAt_ell hx).differentiableAt)

theorem deriv_chi_pos {z : ℝ} (hz : 0 < z) : 0 < deriv chi z := by
  have h0 : deriv ell 0 = 0 := by
    rw [(hasDerivAt_ell (by norm_num)).deriv, deriv_chi_zero]; simp
  have h1 : 0 < deriv ell z := by
    rw [← h0]
    exact deriv_ell_strictMono (show (0 : ℝ) ∈ Ioi (-1 / 2) by norm_num)
      (show z ∈ Ioi (-1 / 2) by simp; linarith) hz
  have hz' : -1 / 2 < z := by linarith
  rw [(hasDerivAt_ell hz').deriv] at h1
  have := chi_pos hz'
  exact (div_pos_iff_of_pos_right this).1 h1

theorem chi_contOn : ContinuousOn chi (Ioi (-1 / 2)) := fun z hz =>
  (contDiffAt_chi hz).continuousAt.continuousWithinAt

theorem chi_strictMono : StrictMonoOn chi (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact chi_contOn.mono (fun z hz => by simp at hz ⊢; linarith)
  · intro z hz
    rw [interior_Ici] at hz
    exact deriv_chi_pos hz

theorem deriv_chi_eq {z : ℝ} (hz : -1 / 2 < z) : deriv chi z = chi z * deriv ell z := by
  rw [(hasDerivAt_ell hz).deriv]
  field_simp [(chi_pos hz).ne']

theorem K_strictMono {z₁ z₂ : ℝ} (h0 : 0 < z₁) (h12 : z₁ < z₂) :
    z₁ ^ 2 * deriv chi z₁ < z₂ ^ 2 * deriv chi z₂ := by
  have h0' : -1 / 2 < z₁ := by linarith
  have h2' : -1 / 2 < z₂ := by linarith
  rw [deriv_chi_eq h0', deriv_chi_eq h2']
  have hc1 := chi_pos h0'
  have hc12 : chi z₁ ≤ chi z₂ :=
    (chi_strictMono (show z₁ ∈ Ici 0 by simp; linarith) (show z₂ ∈ Ici 0 by simp; linarith) h12).le
  have hl1 : 0 < deriv ell z₁ := by
    have := deriv_chi_pos h0; rw [deriv_chi_eq h0'] at this
    exact (pos_iff_pos_of_mul_pos this).1 hc1
  have hl12 : deriv ell z₁ < deriv ell z₂ := deriv_ell_strictMono h0' h2' h12
  have hsq : z₁ ^ 2 < z₂ ^ 2 := by nlinarith
  have A : z₁ ^ 2 * chi z₁ < z₂ ^ 2 * chi z₂ := by nlinarith
  have := mul_lt_mul'' A hl12 (by positivity) hl1.le
  linarith [this, show z₁ ^ 2 * (chi z₁ * deriv ell z₁) = z₁ ^ 2 * chi z₁ * deriv ell z₁ by ring,
    show z₂ ^ 2 * (chi z₂ * deriv ell z₂) = z₂ ^ 2 * chi z₂ * deriv ell z₂ by ring]

theorem gCoeff_eventually {α : ℝ} (hα : -1 < α) :
    gCoeff =ᶠ[𝓝 α] fun β => chi ((1 + β)⁻¹) := by
  filter_upwards [lt_mem_nhds hα] with β hβ
  rw [gCoeff_eq hβ, one_div]

theorem hasDerivAt_zf {α : ℝ} (hα : -1 < α) :
    HasDerivAt (fun β : ℝ => (1 + β)⁻¹) (-((1 + α)⁻¹) ^ 2) α := by
  have h1 : (1 + α) ≠ 0 := by linarith
  refine (((hasDerivAt_id' α).const_add 1).inv h1).congr_deriv ?_
  rw [inv_pow, neg_div, one_div]

theorem hasDerivAt_gCoeff {α : ℝ} (hα : -1 < α) :
    HasDerivAt gCoeff (-((1 + α)⁻¹) ^ 2 * deriv chi ((1 + α)⁻¹)) α := by
  have hz : -1 / 2 < (1 + α)⁻¹ := by
    have : 0 < (1 + α)⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hc := ((contDiffAt_chi hz).differentiableAt (by norm_num)).hasDerivAt
  have := hc.comp α (hasDerivAt_zf hα)
  have := this.congr_of_eventuallyEq (gCoeff_eventually hα)
  exact this.congr_deriv (mul_comm _ _)

theorem deriv_gCoeff_eq {α : ℝ} (hα : -1 < α) :
    deriv gCoeff α = -(((1 + α)⁻¹) ^ 2 * deriv chi ((1 + α)⁻¹)) := by
  rw [(hasDerivAt_gCoeff hα).deriv]; ring

theorem contDiffOn_gCoeff : ContDiffOn ℝ 1 gCoeff (Ioi (-1)) := by
  intro α hα
  simp only [mem_Ioi] at hα
  have hz : -1 / 2 < (1 + α)⁻¹ := by
    have : 0 < (1 + α)⁻¹ := inv_pos.2 (by linarith)
    linarith
  have h1 : ContDiffAt ℝ 1 (fun β : ℝ => (1 + β)⁻¹) α :=
    (contDiffAt_const.add contDiffAt_id).inv (by simp; linarith)
  have := (contDiffAt_chi hz).comp α h1
  exact (this.congr_of_eventuallyEq (gCoeff_eventually hα)).contDiffWithinAt

theorem continuousOn_deriv_gCoeff : ContinuousOn (deriv gCoeff) (Ioi (-1)) :=
  contDiffOn_gCoeff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

theorem continuousAt_deriv_chi_zero : ContinuousAt (deriv chi) 0 := by
  have hcd : ContDiffOn ℝ 1 chi (Ioi (-1 / 2)) := fun z hz => (contDiffAt_chi hz).contDiffWithinAt
  exact (hcd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
    (isOpen_Ioi.mem_nhds (by norm_num))

theorem tendsto_zf : Tendsto (fun β : ℝ => (1 + β)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)

end SecondBestMatch.C53Aux

open Set Filter Topology SecondBestMatch SecondBestMatch.C53Aux in
theorem solution :
    StrictAntiOn gCoeff (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) gCoeff ∧
      (∀ α : ℝ, 0 ≤ α → DifferentiableAt ℝ gCoeff α) ∧
      ContinuousOn (deriv gCoeff) (Ici 0) ∧ StrictMonoOn (deriv gCoeff) (Ici 0) ∧
      deriv gCoeff '' Ici 0 = Ico (-1) 0 ∧
      Tendsto gCoeff atTop (𝓝 (1 / 2)) := by
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-1) := fun x hx => by simp at hx ⊢; linarith
  have hdiff : ∀ α : ℝ, 0 ≤ α → DifferentiableAt ℝ gCoeff α :=
    fun α hα => (hasDerivAt_gCoeff (by linarith)).differentiableAt
  have hcont : ContinuousOn gCoeff (Ici 0) := fun α hα =>
    (hdiff α hα).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (deriv gCoeff) (Ici 0) := continuousOn_deriv_gCoeff.mono hsub
  have hzpos : ∀ α : ℝ, 0 ≤ α → 0 < (1 + α)⁻¹ := fun α hα => inv_pos.2 (by linarith)
  have hmono : StrictMonoOn (deriv gCoeff) (Ici 0) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    rw [deriv_gCoeff_eq (by linarith), deriv_gCoeff_eq (by linarith)]
    have hlt : (1 + b)⁻¹ < (1 + a)⁻¹ := by
      apply inv_strictAnti₀ (by linarith) (by linarith)
    have := K_strictMono (hzpos b hb) hlt
    linarith
  have hneg : ∀ α : ℝ, 0 ≤ α → deriv gCoeff α < 0 := by
    intro α hα
    rw [deriv_gCoeff_eq (by linarith)]
    have := deriv_chi_pos (hzpos α hα)
    have := hzpos α hα
    have : 0 < ((1 + α)⁻¹) ^ 2 * deriv chi ((1 + α)⁻¹) := by positivity
    linarith
  have h0 : deriv gCoeff 0 = -1 := by
    rw [deriv_gCoeff_eq (by norm_num)]; simp [deriv_chi_one]
  have hlim : Tendsto (deriv gCoeff) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => -(z ^ 2 * deriv chi z)) 0 :=
      ((continuousAt_id.pow 2).mul continuousAt_deriv_chi_zero).neg
    have := hc.tendsto.comp tendsto_zf
    simp only [deriv_chi_zero] at this
    norm_num at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    simp only [Function.comp]
    rw [deriv_gCoeff_eq (by linarith)]
  refine ⟨?_, ?_, hdiff, hdc, hmono, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont
    intro α hα
    rw [interior_Ici] at hα
    exact hneg α (le_of_lt hα)
  · exact StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont (hmono.mono interior_subset)
  · ext y
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨?_, hneg α hα⟩
      rw [← h0]
      rcases (mem_Ici.1 hα).eq_or_lt with h | h
      · rw [← h]
      · exact (hmono (by simp) hα h).le
    · rintro ⟨hy1, hy2⟩
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((hlim.eventually (lt_mem_nhds hy2)).and (eventually_ge_atTop 0))
      have hT0 := (hT T le_rfl).2
      have hTy := (hT T le_rfl).1
      have := intermediate_value_Icc hT0 (hdc.mono (Icc_subset_Ici_self))
      rw [h0] at this
      obtain ⟨α, hα, hαy⟩ := this ⟨hy1, hTy.le⟩
      exact ⟨α, hα.1, hαy⟩
  · have hc : ContinuousAt chi 0 := (contDiffAt_chi (by norm_num)).continuousAt
    have := hc.tendsto.comp tendsto_zf
    rw [chi_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    simp only [Function.comp]
    rw [gCoeff_eq (by linarith), one_div]
