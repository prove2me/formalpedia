-- Prove2me | solution 1 for SymBoolFunc.endpoint_params_all
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:09.347821+00:00
-- url     : https://prove2.me/submissions/3b31f5b4-d865-4872-ae48-19a761b76ffa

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

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

/-- Parameters, part 1: `1 ≤ m`, `(C_h+3)ℓ + H₀ + 8 ≤ m` and `K ≤ m`, for `m ≥ sℓM/2`. -/
theorem endpoint_params_one {M ℓ s m w H₀ K CE CK Ch : ℝ} (hCE : 0 ≤ CE) (hCK : 0 ≤ CK)
    (hCh : 0 ≤ Ch) (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ) (hsa : 2 * (Ch + CE + CK + 11) ≤ s)
    (hmlo : s * ℓ * M / 2 ≤ m) (hw : 1 ≤ w) (hH₀ : H₀ = CE * M * ℓ / w)
    (hK : K ≤ CK * M * ℓ / (s ^ 2 * w)) :
    1 ≤ m ∧ (Ch + 3) * ℓ + H₀ + 8 ≤ m ∧ K ≤ m := by
  have hs1 : 22 ≤ s := by linarith
  have hℓM : ℓ ≤ ℓ * M := by nlinarith
  have hℓM1 : 1 ≤ ℓ * M := by linarith
  have hm : s / 2 * (ℓ * M) ≤ m := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hH : H₀ ≤ CE * (ℓ * M) := by
      rw [hH₀, show CE * (ℓ * M) = CE * M * ℓ by ring]
      exact div_le_self (by positivity) hw
    have e1 : (Ch + 3) * ℓ ≤ (Ch + 3) * (ℓ * M) := mul_le_mul_of_nonneg_left hℓM (by linarith)
    have e3 : (Ch + CE + 11) * (ℓ * M) ≤ s / 2 * (ℓ * M) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  · have e1 : CK * M * ℓ / (s ^ 2 * w) ≤ CK * (ℓ * M) := by
      rw [show CK * (ℓ * M) = CK * M * ℓ by ring]
      exact div_le_self (by positivity) (by nlinarith)
    have e2 : CK * (ℓ * M) ≤ s / 2 * (ℓ * M) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- Parameters, part 2: `(C_h+2)ℓ + 4 ≤ κ m`. -/
theorem endpoint_params_two {M ℓ s m w κ c₁ Ch : ℝ} (hc1 : 0 < c₁) (hCh : 0 ≤ Ch)
    (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ) (hsb : 8 * (Ch + 6) / c₁ ≤ s) (hmlo : s * ℓ * M / 2 ≤ m)
    (hw : 1 ≤ w) (hκlo : c₁ * w / (4 * M) ≤ κ) : (Ch + 2) * ℓ + 4 ≤ κ * m := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsb
  have e1 : c₁ * w / (4 * M) * (s * ℓ * M / 2) ≤ κ * m :=
    mul_le_mul hκlo hmlo (by positivity) (le_trans (by positivity) hκlo)
  have e2 : c₁ * w / (4 * M) * (s * ℓ * M / 2) = c₁ * w * s * ℓ / 8 := by
    field_simp; ring
  have e3 : 8 * (Ch + 6) ≤ c₁ * s := by have := (div_le_iff₀ hc1).mp hsb; linarith
  have e4 : c₁ * s * ℓ ≤ c₁ * w * s * ℓ := by
    have : c₁ * s * ℓ * 1 ≤ c₁ * s * ℓ * w := mul_le_mul_of_nonneg_left hw (by positivity)
    linarith
  have e5 : 8 * (Ch + 6) * ℓ ≤ c₁ * s * ℓ := mul_le_mul_of_nonneg_right e3 (by linarith)
  nlinarith

/-- Parameters, part 3: `m e^{200} ≤ S`. -/
theorem endpoint_params_three {M ℓ s m w Sg c₁ : ℝ} (hc1 : 0 < c₁) (hM : 0 ≤ M)
    (hℓ : 0 ≤ ℓ) (hsc : Real.exp 200 / (c₁ ^ 2 / 4) ≤ s) (hm1 : m ≤ s * ℓ * M)
    (hw : 1 ≤ w) (hSlo : c₁ ^ 2 / 4 * w ^ 2 * (s ^ 2 * ℓ * M) ≤ Sg) :
    m * Real.exp 200 ≤ Sg := by
  have hcS0 : 0 < c₁ ^ 2 / 4 := by positivity
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsc
  have e1 : Real.exp 200 ≤ c₁ ^ 2 / 4 * s := by rwa [div_le_iff₀ hcS0, mul_comm] at hsc
  have e2 : m * Real.exp 200 ≤ (s * ℓ * M) * (c₁ ^ 2 / 4 * s) :=
    mul_le_mul hm1 e1 (Real.exp_pos _).le (by positivity)
  have e3 : c₁ ^ 2 / 4 * (s ^ 2 * ℓ * M) ≤ c₁ ^ 2 / 4 * w ^ 2 * (s ^ 2 * ℓ * M) := by
    have : (1 : ℝ) ≤ w ^ 2 := by nlinarith
    have h0 : 0 ≤ c₁ ^ 2 / 4 * (s ^ 2 * ℓ * M) := by positivity
    nlinarith
  nlinarith

/-- Parameters, part 4a: `L = log(S/m) ≤ 2w + (δ₀/2) s` with `δ₀ = 0.05 c_S`. -/
theorem endpoint_params_L {M ℓ s m w Sg c₁ : ℝ} (hc1 : 0 < c₁) (hc1' : c₁ ≤ 1 / 2)
    (hM : 0 < M) (hℓ : 0 < ℓ) (hs : 0 < s) (hmlo : s * ℓ * M / 2 ≤ m) (hw : 1 ≤ w)
    (hShi : Sg ≤ c₁ ^ 2 * w ^ 2 * (s ^ 2 * ℓ * M)) (hSpos : 0 < Sg)
    (hlog : Real.log (s ^ 2) ≤ 0.05 * (c₁ ^ 2 / 4) * s) :
    Real.log (Sg / m) ≤ 2 * w + 0.05 * (c₁ ^ 2 / 4) * s / 2 := by
  have hw0 : 0 < w := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmlo
  have hSm : Sg / m ≤ 2 * c₁ ^ 2 * w ^ 2 * s := by
    rw [div_le_iff₀ hm0]
    calc Sg ≤ c₁ ^ 2 * w ^ 2 * (s ^ 2 * ℓ * M) := hShi
      _ = 2 * c₁ ^ 2 * w ^ 2 * s * (s * ℓ * M / 2) := by ring
      _ ≤ 2 * c₁ ^ 2 * w ^ 2 * s * m := mul_le_mul_of_nonneg_left hmlo (by positivity)
  calc Real.log (Sg / m) ≤ Real.log (2 * c₁ ^ 2 * w ^ 2 * s) :=
        Real.log_le_log (div_pos hSpos hm0) hSm
    _ = Real.log (2 * c₁ ^ 2) + 2 * Real.log w + Real.log s := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 2 * w + 0.05 * (c₁ ^ 2 / 4) * s / 2 := by
        have e1 : Real.log (2 * c₁ ^ 2) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
        have e2 : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
        have e3 : Real.log s = Real.log (s ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
        rw [e3]; linarith

/-- Parameters, part 4b: the exponent of Step 3. -/
theorem endpoint_params_four {M ℓ s m w Sg c₁ Ch CF L : ℝ} (hc1 : 0 < c₁) (hCh : 0 ≤ Ch)
    (_hCF : 0 ≤ CF) (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ) (hs : 0 < s)
    (hsd : (Ch + 4 + 0.0505 * CF * c₁) / (0.03635 * (c₁ ^ 2 / 4)) ≤ s ^ 2)
    (hse : 107 / (0.03635 * (c₁ ^ 2 / 4)) ≤ s) (hm1 : m ≤ s * ℓ * M) (hw : 1 ≤ w)
    (hSlo : c₁ ^ 2 / 4 * w ^ 2 * (s ^ 2 * ℓ * M) ≤ Sg) (hL0 : 0 ≤ L)
    (hLle : L ≤ 2 * w + 0.05 * (c₁ ^ 2 / 4) * s / 2) :
    Ch * ℓ + m * L + 105 * m + 4 ≤ 0.977 * (1 / (10 * w)) * Sg - 0.0505 * CF * c₁ * M * ℓ := by
  set cS := c₁ ^ 2 / 4 with hcS
  have hcS0 : 0 < cS := by positivity
  have hw0 : 0 < w := by linarith
  have hℓM1 : 1 ≤ ℓ * M := by nlinarith
  have hm0' : m * L ≤ s * ℓ * M * (2 * w + 0.05 * cS * s / 2) :=
    mul_le_mul hm1 hLle hL0 (by positivity)
  have hRHS : 0.0977 * cS * w * s ^ 2 * (ℓ * M) ≤ 0.977 * (1 / (10 * w)) * Sg := by
    have e : 0.977 * (1 / (10 * w)) * (cS * w ^ 2 * (s ^ 2 * ℓ * M)) =
        0.0977 * cS * w * s ^ 2 * (ℓ * M) := by field_simp; ring
    have : 0.977 * (1 / (10 * w)) * (cS * w ^ 2 * (s ^ 2 * ℓ * M)) ≤
        0.977 * (1 / (10 * w)) * Sg := mul_le_mul_of_nonneg_left hSlo (by positivity)
    linarith
  have hd : Ch + 4 + 0.0505 * CF * c₁ ≤ 0.03635 * cS * s ^ 2 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 0.03635 * cS)).mp hsd; linarith
  have he : 107 ≤ 0.03635 * cS * s := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 0.03635 * cS)).mp hse; linarith
  have hsq : 107 * s ≤ 0.03635 * cS * s ^ 2 := by nlinarith
  have hkey : Ch + 4 + 0.0505 * CF * c₁ + 2 * w * s + 0.025 * cS * s ^ 2 + 105 * s ≤
      0.0977 * cS * w * s ^ 2 := by
    have e1 : 0.025 * cS * s ^ 2 * 1 ≤ 0.025 * cS * s ^ 2 * w :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have e2 : 105 * s * 1 ≤ 105 * s * w := mul_le_mul_of_nonneg_left hw (by positivity)
    have e3 : 107 * s * w ≤ 0.03635 * cS * s ^ 2 * w := mul_le_mul_of_nonneg_right hsq hw0.le
    have e4 : 0.03635 * cS * s ^ 2 * 1 ≤ 0.03635 * cS * s ^ 2 * w :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    nlinarith
  have hfin : (ℓ * M) * (Ch + 4 + 2 * w * s + 0.025 * cS * s ^ 2 + 105 * s) ≤
      (ℓ * M) * (0.0977 * cS * w * s ^ 2 - 0.0505 * CF * c₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCh' : Ch * ℓ ≤ Ch * (ℓ * M) := mul_le_mul_of_nonneg_left (by nlinarith) hCh
  have h4 : (4 : ℝ) ≤ 4 * (ℓ * M) := by linarith
  have hCF' : 0.0505 * CF * c₁ * M * ℓ = 0.0505 * CF * c₁ * (ℓ * M) := by ring
  nlinarith

set_option maxHeartbeats 800000 in
-- many real-arithmetic steps in one declaration
/-- All parameter inequalities of Theorem `thm:endpoint-comparison`, for `Λ` above explicit
thresholds. -/
theorem endpoint_params_all__sol {M ℓ Λ r w Sg κ H₀ K c₁ CE CK Ch CF X₀ : ℝ} {m : ℕ}
    (hc1 : 0 < c₁) (hc1' : c₁ ≤ 1 / 2) (hCE : 0 ≤ CE) (hCK : 0 ≤ CK) (hCh : 0 ≤ Ch)
    (hCF : 0 ≤ CF)
    (hX₀ : ∀ x : ℝ, X₀ ≤ x → Real.log x ≤ 0.05 * (c₁ ^ 2 / 4) * Real.sqrt x) (hΛX : X₀ ≤ Λ)
    (hΛs₀ : (max (max (2 * (Ch + CE + CK + 11)) (8 * (Ch + 6) / c₁))
      (max (Real.exp 200 / (c₁ ^ 2 / 4)) (107 / (0.03635 * (c₁ ^ 2 / 4))))) ^ 2 ≤ Λ)
    (hΛd : (Ch + 4 + 0.0505 * CF * c₁) / (0.03635 * (c₁ ^ 2 / 4)) ≤ Λ)
    (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hr : r = Λ * ℓ * M) (hm : m = ⌊r / Real.sqrt Λ⌋₊)
    (hw : 1 ≤ w) (hSlo : c₁ ^ 2 / 4 * w ^ 2 * r ≤ Sg) (hShi : Sg ≤ c₁ ^ 2 * w ^ 2 * r)
    (hκlo : c₁ * w / (4 * M) ≤ κ) (hH₀ : H₀ = CE * M * ℓ / w)
    (hK : K ≤ CK * M * ℓ / (Λ * w)) :
    1 ≤ m ∧ (Ch + 3) * ℓ + H₀ + 8 ≤ m ∧ (Ch + 2) * ℓ + 4 ≤ κ * m ∧
      m * Real.exp 200 ≤ Sg ∧ K ≤ m ∧
      Ch * ℓ + m * Real.log (Sg / m) + 105 * m + 4 ≤
        0.977 * (1 / (10 * w)) * Sg - 0.0505 * CF * c₁ * M * ℓ ∧ 23 * (m : ℝ) < r := by
  set cS := c₁ ^ 2 / 4 with hcS
  have hcS0 : 0 < cS := by positivity
  set s₀ := max (max (2 * (Ch + CE + CK + 11)) (8 * (Ch + 6) / c₁))
    (max (Real.exp 200 / cS) (107 / (0.03635 * cS))) with hs₀
  have hs₀0 : 0 ≤ s₀ := (by positivity : (0 : ℝ) ≤ 2 * (Ch + CE + CK + 11)).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by
    have : (22 : ℝ) ≤ s₀ := le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    nlinarith) hΛs₀
  set s := Real.sqrt Λ with hsdef
  have hs2 : s ^ 2 = Λ := Real.sq_sqrt hΛ0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hΛ0
  have hss₀ : s₀ ≤ s := Real.le_sqrt_of_sq_le hΛs₀
  have hsa : 2 * (Ch + CE + CK + 11) ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hss₀
  have hsb : 8 * (Ch + 6) / c₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hss₀
  have hsc : Real.exp 200 / cS ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hss₀
  have hse : 107 / (0.03635 * cS) ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hss₀
  have hsd : (Ch + 4 + 0.0505 * CF * c₁) / (0.03635 * cS) ≤ s ^ 2 := by rw [hs2]; exact hΛd
  have hlog : Real.log (s ^ 2) ≤ 0.05 * cS * s := by rw [hs2]; exact hX₀ Λ hΛX
  have hs22 : (22 : ℝ) ≤ s := le_trans (by linarith) hsa
  have hr' : r = s ^ 2 * ℓ * M := by rw [hr, hs2]
  have hrs : r / s = s * ℓ * M := by rw [hr']; field_simp
  have hrpos : 0 < r := by rw [hr']; positivity
  have hm1' : (m : ℝ) ≤ s * ℓ * M := by
    rw [hm, ← hrs]; exact Nat.floor_le (div_nonneg hrpos.le hs0.le)
  have hsℓM : (44 : ℝ) ≤ s * ℓ * M := by
    have : (22 : ℝ) ≤ s * ℓ := by nlinarith
    nlinarith
  have hm2' : s * ℓ * M / 2 ≤ m := by
    have h := Nat.lt_floor_add_one (r / s)
    rw [← hm, hrs] at h
    linarith
  have hSlo' : cS * w ^ 2 * (s ^ 2 * ℓ * M) ≤ Sg := by rw [← hr']; exact hSlo
  have hShi' : Sg ≤ c₁ ^ 2 * w ^ 2 * (s ^ 2 * ℓ * M) := by rw [← hr']; exact hShi
  have hK' : K ≤ CK * M * ℓ / (s ^ 2 * w) := by rw [hs2]; exact hK
  obtain ⟨hm1R, hmH, hKm⟩ := endpoint_params_one hCE hCK hCh hM hℓ.le hsa hm2' hw hH₀ hK'
  have hκm := endpoint_params_two hc1 hCh hM hℓ.le hsb hm2' hw hκlo
  have hSgm := endpoint_params_three hc1 (by linarith) (by linarith) hsc hm1' hw hSlo'
  have hSgpos : 0 < Sg := lt_of_lt_of_le (by positivity) hSgm
  have hLle := endpoint_params_L hc1 hc1' (by linarith) (by linarith) hs0 hm2' hw hShi' hSgpos
    hlog
  have hL0 : 0 ≤ Real.log (Sg / m) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have : (m : ℝ) ≤ m * Real.exp 200 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by norm_num))
    linarith
  have hX3 := endpoint_params_four hc1 hCh hCF hM hℓ.le hs0 hsd hse hm1' hw hSlo' hL0 hLle
  refine ⟨by exact_mod_cast hm1R, hmH, hκm, hSgm, hKm, hX3, ?_⟩
  have hc2 : c₁ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hc1.le hc1' 2
  have h24 : (24 : ℝ) ≤ s := le_trans (by
    rw [le_div_iff₀ (by positivity), hcS]
    linarith) hse
  have e : r = s * (s * ℓ * M) := by rw [hr']; ring
  have hp : 0 < s * ℓ * M := by positivity
  have h1 : 23 * (m : ℝ) ≤ 23 * (s * ℓ * M) := by linarith
  have h2 : 23 * (s * ℓ * M) < s * (s * ℓ * M) := mul_lt_mul_of_pos_right (by linarith) hp
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_params_all__sol := @SymBoolFunc.endpoint_params_all__sol
