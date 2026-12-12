-- Prove2me | solution 1 for SymBoolFunc.inner_count_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:04:05.843323+00:00
-- url     : https://prove2.me/submissions/f087f160-bdcb-4dfc-92e8-77429dbea784

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_3b.hex_8d.Thm_SymBoolFunc_inner_value_le
import Theorems.hex_48.hex_c0.Thm_SymBoolFunc_root_count_arith
import Theorems.hex_aa.hex_f4.Thm_SymBoolFunc_small_component_root_count

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

theorem heights_constants :
    0 ≤ hgtC1 ∧ hgtC1 ≤ hgtC2 ∧ hgtC2 ≤ hgtCE ∧ hgtC3 + 4 / cOne ≤ hgtCE ∧ hgtCf ≤ hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  -- comparison of the constants
  have hC1n : 0 ≤ hgtC1 := le_trans (by positivity) hgtC1_ge
  have hC12 : hgtC1 ≤ hgtC2 := by
    unfold hgtC2; have : 0 ≤ 16 / cOne := by positivity
    linarith
  have hlog16 : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
    have : 0 ≤ 16 * CDeg / cOne := by positivity
    linarith)
  have hC3n : 0 ≤ hgtC3 := by
    unfold hgtC3
    have : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) := by
      positivity
    have : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    linarith
  have hlogf1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlogf2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    have := cEta_le
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hCfn : 0 ≤ hgtCf := by
    unfold hgtCf
    have : 0 ≤ standingConsts.Ch / cEta := by positivity
    linarith
  have hC2n : 0 ≤ hgtC2 := hC1n.trans hC12
  have hCE2 : hgtC2 ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  have hCE3 : hgtC3 + 4 / cOne ≤ hgtCE := by unfold hgtCE; linarith
  have hCEf : hgtCf ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  exact ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩

theorem hgtCE_pos : 0 < hgtCE := by
  obtain ⟨hC1n, hC12, hCE2, -, -⟩ := heights_constants
  have h1 := hgtC1_ge
  have : 0 < 40 / cOne := by have := cOne_pos; positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem rc_window {n d i : ℕ} (hi : i + 2 ≤ 2 * d) (hd : d ≤ n / 2 + 1 + i) :
    |((n / 2 + 1 + i - d : ℕ) : ℝ) - n / 2| ≤ d := by
  have h := Nat.div_add_mod n 2
  have hm : n % 2 ≤ 1 := by omega
  have h' : (n : ℝ) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by exact_mod_cast h.symm
  have hm' : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (n % 2 : ℕ) := Nat.cast_nonneg _
  have hNR : ((n / 2 + 1 + i - d : ℕ) : ℝ) = (n / 2 : ℕ) + 1 + i - d := by
    push_cast [hd]; ring
  have hi' : (i : ℝ) + 2 ≤ 2 * d := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_le, hNR]
  constructor <;> linarith

theorem rc_final {k CH M ℓ a : ℝ} (ha : 0 < a) (h : k * (a / 4) ≤ CH * M ^ 2 * ℓ ^ 2) :
    k ≤ 4 * CH * M ^ 2 * ℓ ^ 2 / a := by
  rw [le_div_iff₀ ha]; linarith

open Finset in
/-- Steps 1–5 of Lemma `lem:root-count`: the inner roots number at most
`4 C_H M² ℓ²/(n τ α₂)`. -/
theorem inner_count_le__sol (F : FilterData C W η) {CF τ α α₂ θ D₀ : ℝ}
    (hαF : IsFarAngle CF F τ (α₂ - 4 * τ) α) (hτ : 0 < τ) (hθ0 : 0 < θ) (hητ : η ≤ τ / 4)
    (hθα : θ ≤ α₂ - 8 * τ) (h16 : 16 * τ ≤ α₂) (hαα : α ≤ α₂) (hα₁α : α₂ - 4 * τ ≤ α)
    (hα₂κ : α₂ ≤ 2.02 * W.kappa) (hα₂1 : α₂ ≤ 1 / 16) (hαt : α₂ ≤ defectAngle n W.t)
    (hσ1 : W.sigma ≤ 1) (hσ8 : 8 * τ ≤ W.sigma) (hσw : W.sigma ≤ 4 * W.w * τ) (hw1 : 1 ≤ W.w)
    (ht1 : 1 ≤ W.t)
    (hsep : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, (τ / 128) ^ Multiset.card (sepRoots C.Pc α₂) ≤
      ((sepRoots C.Pc α₂).map fun a ↦ ‖ζ - rootZeta a‖).prod)
    (hDr : Multiset.card (nearRoots F α) + F.K < deficitScale Λs n)
    (hDα : ((Multiset.card (nearRoots F α) + F.K : ℕ) : ℝ) ≤ n * (α₂ - 4 * τ) ^ 2 / 2)
    (hSep : (Multiset.card (sepRoots C.Pc α₂) : ℝ) ≤ D₀)
    (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂)
    (hK : (F.K : ℝ) ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w))
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (h8d : 8 * C.d < n - 2 * W.t) (hdle : (C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n)
    (hκn : 1 / (n : ℝ) ≤ W.kappa) (hlam1 : 1 ≤ scaleLam Λs n)
    (hscale : 16 * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n ≤ n * α₂)
    (hΛC : 4.5 * hgtCK + CDeg + CF + hgtCE + 5 ≤ scaleLam Λs n)
    (hM1 : 1 ≤ (scaleM Λs n : ℝ)) (hMτ : 1 ≤ (scaleM Λs n : ℝ) * τ) (hCF : 0 ≤ CF)
    (hHC : (C.d : ℝ) * Real.log (4 * Real.sqrt C.d) ≤
      CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2) (hCH : 0 < CHank) :
    ((∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a : ℕ) : ℝ) ≤
      4 * CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / (n * τ * α₂) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hα₂0 : 0 < α₂ := by linarith
  have hη0 := F.eta_pos
  have hCK := hgtCK_pos
  have hCE := hgtCE_pos
  have hCD : (1 : ℝ) ≤ CDeg := one_le_CDeg
  have hℓ1 := ellOf_gt_one n
  set k := ∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a with hk
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, Nat.cast_zero]; positivity
  set d := C.d with hd
  set ε := Real.exp (-(n * τ * α₂ / 4)) with hε
  set b : ℤ := ((n / 2 : ℕ) : ℤ) - d + 1 with hb
  have hℓe : Real.exp (ellOf n) = n + 3 := by rw [ellOf, Real.exp_log (by positivity)]
  have hsmall : ∀ i : ℕ, i < 2 * d - 1 →
      ‖seqComponent C.Pc (zoneIn F α θ) C.yc (b + i)‖ ≤ ε := by
    intro i hi
    have hdn : d ≤ n / 2 + 1 + i := by omega
    have hNb : b + i = ((n / 2 + 1 + i - d : ℕ) : ℤ) := by rw [hb]; omega
    have hNn : n / 2 + 1 + i - d ≤ n := by omega
    rw [hNb]
    refine (inner_value_le F hαF hτ hθ0 hητ hθα h16 rfl hαα hα₂κ hα₂1 hαt hσ1 ht1
      (by positivity : (0 : ℝ) < τ / 128) hsep hkpos hDr hDα hd1 hd2 hd3 hNn).trans ?_
    have hNd := rc_window (n := n) (d := d) (i := i) (by omega) hdn
    refine root_count_arith (Λs := scaleLam Λs n) (w := W.w) (D₀ := D₀) (CE := hgtCE)
      (CK := hgtCK) (CDeg := CDeg) hn hτ h16 hα₂1 hα₁α hαα hθ0 hθα hσ8 hσw hw1 hlam1
      hK hSep hCL ?_ ?_ hκn hℓe hℓ1.le hM1 hMτ hCF hCE.le hCK.le (by linarith) hscale hΛC
    · have h1 : |((n / 2 + 1 + i - d : ℕ) : ℝ) - n / 2| * η ≤ d * τ :=
        mul_le_mul hNd (by linarith) hη0.le (Nat.cast_nonneg _)
      have h2 : (d : ℝ) * τ ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ :=
        mul_le_mul_of_nonneg_right hdle hτ.le
      have e : CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) =
          CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ := by ring
      linarith
    · rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hw1
        (by positivity : (0 : ℝ) ≤ hgtCE * scaleM Λs n * ellOf n)
      linarith
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (n : ℝ) * τ * α₂ := by positivity
    linarith)
  obtain ⟨-, hlog⟩ := small_component_root_count C W (zoneIn F α θ) hkpos (Real.exp_pos _) hε1
    b (by rw [hb]; omega) (by rw [hb]; omega) hsmall
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at hlog
  have hlog' : (k : ℝ) * (n * τ * α₂ / 4) ≤ d * Real.log (4 * Real.sqrt d) := by
    rw [hk, Nat.cast_sum]; exact hlog
  exact rc_final (by positivity) (hlog'.trans hHC)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.inner_count_le__sol := @SymBoolFunc.inner_count_le__sol
