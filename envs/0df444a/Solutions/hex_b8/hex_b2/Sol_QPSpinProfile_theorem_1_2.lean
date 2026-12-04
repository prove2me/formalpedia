-- Prove2me | solution 1 for QPSpinProfile.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:53:29.533242+00:00
-- url     : https://prove2.me/submissions/940d0756-949d-4a16-8991-7196c3689205

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_5f.hex_9a.Def_QPSpinProfile_prodStatesOn
import Theorems.hex_6d.hex_08.Thm_QPSpinProfile_lemma_2_6_v2
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum
import Definitions.hex_be.hex_9d.Def_QPSpinProfile_IsConditioningBenchmark
import Theorems.hex_32.hex_eb.Thm_QPSpinProfile_corollary_2_7
import Theorems.hex_52.hex_8d.Thm_QPSpinProfile_lemma_2_8
import Theorems.hex_77.hex_47.Thm_QPSpinProfile_lemma_2_9

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.C27

open Matrix MeasureTheory QPSpinProfile
open scoped ComplexOrder

theorem prod_ne (n : ℕ) : (prodStates n).Nonempty := by
  refine ⟨_, fun _ a => if a = 0 then 1 else 0, fun _ => ?_, rfl⟩
  simp [Fin.sum_univ_two]

theorem prod_dens (n : ℕ) : ∀ σ ∈ prodStates n, WildeQIT.IsDensityOperator σ := by
  rintro σ ⟨ψ, hψ, rfl⟩
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace_vecMulVec]
  unfold dotProduct
  have h : ∀ x : Fin n → Fin 2, (∏ s, ψ s (x s)) * (star fun x : Fin n → Fin 2 => ∏ s, ψ s (x s)) x
      = ∏ s, ((‖ψ s (x s)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun x _ => h x,
    ← Fintype.prod_sum (fun s a => ((‖ψ s a‖ ^ 2 : ℝ) : ℂ))]
  refine Finset.prod_eq_one fun s _ => ?_
  rw [← Complex.ofReal_sum, hψ s, Complex.ofReal_one]

/-- integral of the square root of an entropy bound -/
theorem int_bound (r a b B c M : ℝ) (I : ℝ → ENNReal) (hr : 0 < r) (hM : 0 < M)
    (hMb : a + c + b * (Real.log B - Real.log (2 * r) + 1) ≤ M)
    (hI : ∀ ε, 0 < ε → ε ≤ 2 * r → 0 ≤ a + c + b * (Real.log B - Real.log ε) ∧
      I ε ≤ ENNReal.ofReal (Real.sqrt (a + c + b * (Real.log B - Real.log ε)))) :
    ∫⁻ ε in Set.Ioc 0 (2 * r), I ε ≤ ENNReal.ofReal (2 * r * Real.sqrt M) := by
  set s := Real.sqrt M with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hM
  have h2r : (0:ℝ) ≤ 2 * r := by linarith
  set f : ℝ → ℝ := fun ε => ((a + c + b * (Real.log B - Real.log ε)) / s + s) / 2 with hf
  have hlog : IntervalIntegrable Real.log volume 0 (2 * r) := intervalIntegral.intervalIntegrable_log'
  have h1 : IntervalIntegrable (fun ε => Real.log B - Real.log ε) volume 0 (2 * r) :=
    intervalIntegrable_const.sub hlog
  have h2 : IntervalIntegrable (fun ε => a + c + b * (Real.log B - Real.log ε)) volume 0 (2 * r) :=
    intervalIntegrable_const.add (h1.const_mul b)
  have h3 : IntervalIntegrable f volume 0 (2 * r) :=
    ((h2.div_const s).add intervalIntegrable_const).div_const 2
  have hfi : IntegrableOn f (Set.Ioc 0 (2 * r)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2r).1 h3
  have hfnn : ∀ ε ∈ Set.Ioc 0 (2 * r), 0 ≤ f ε := by
    intro ε hε
    have := (hI ε hε.1 hε.2).1
    simp only [hf]
    positivity
  have hle : ∀ ε ∈ Set.Ioc 0 (2 * r), I ε ≤ ENNReal.ofReal (f ε) := by
    intro ε hε
    obtain ⟨hy, h⟩ := hI ε hε.1 hε.2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hf]
    set y := a + c + b * (Real.log B - Real.log ε)
    have hsq := Real.sq_sqrt hy
    have : Real.sqrt y * (2 * s) ≤ y + s ^ 2 := by nlinarith [sq_nonneg (Real.sqrt y - s)]
    have e : (y / s + s) / 2 = (y + s ^ 2) / (2 * s) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact this
  refine (setLIntegral_mono' measurableSet_Ioc hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hfnn))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le h2r]
  have e : ∫ ε in (0:ℝ)..(2 * r), f ε
      = (2 * r * (a + c + b * (Real.log B - Real.log (2 * r) + 1)) / s + 2 * r * s) / 2 := by
    simp only [hf]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h2.div_const s)
      intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const (h1.const_mul b),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hlog, integral_log]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_mul, add_zero]
    ring
  rw [e]
  have hMs : M = s ^ 2 := (Real.sq_sqrt hM.le).symm
  have h4 : 2 * r * (a + c + b * (Real.log B - Real.log (2 * r) + 1)) / s ≤ 2 * r * s := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hMb h2r
    nlinarith
  linarith

/-- one-step comparison bound -/
theorem core : ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r a b B : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r → 1 ≤ 2 * r * n →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      0 ≤ a → 0 ≤ b → 1 ≤ B →
      (∀ ε : ℝ, 0 < ε → ε ≤ 2 * r →
        coverNum ε (profileClass n p Cn) ≠ ⊤ ∧
        Real.log ((coverNum ε (profileClass n p Cn)).toNat : ℝ) ≤ a + b * Real.log (B / ε)) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
        ≤ ENNReal.ofReal (C * (2 * r *
              Real.sqrt (a + b * Real.log (Real.exp 1 * B * n) + ((n:ℝ) + 1) * Real.log 2)
            + Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p))) := by
  obtain ⟨C, hC, h26⟩ := lemma_2_6_v2
  refine ⟨C, hC, ?_⟩
  intro n p m Cn Bn r a b B hp hpn hm hr h2rn hCne hCd hBne hBd happ ha hb hB hent
  obtain ⟨hI, hint, htail⟩ := h26 n p m Cn Bn r hp hpn hm hr hCne hCd hBne hBd happ
  refine ⟨?_, hint, htail⟩
  refine hI.trans ?_
  have hn : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := ((n:ℝ) + 1) * Real.log 2 with hc
  set M := a + b * Real.log (Real.exp 1 * B * n) + c with hM
  have hB0 : 0 < B := by linarith
  have hlogeBn : Real.log (Real.exp 1 * B * n) = 1 + Real.log B + Real.log n := by
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero 1) hB0.ne') hn.ne',
      Real.log_mul (Real.exp_ne_zero 1) hB0.ne', Real.log_exp]
  have hcpos : 0 < c := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hMpos : 0 < M := by
    have h1 : 0 ≤ Real.log (Real.exp 1 * B * n) := by
      rw [hlogeBn]
      have := Real.log_nonneg hB
      have := Real.log_nonneg hn1
      linarith
    have := mul_nonneg hb h1
    rw [hM]
    linarith
  have hMb : a + c + b * (Real.log B - Real.log (2 * r) + 1) ≤ M := by
    have h1 : -Real.log (2 * r) ≤ Real.log n := by
      have h2 : 0 ≤ Real.log (2 * r * n) := Real.log_nonneg h2rn
      rw [Real.log_mul (by positivity) hn.ne'] at h2
      linarith
    have h3 : b * (Real.log B - Real.log (2 * r) + 1) ≤ b * Real.log (Real.exp 1 * B * n) := by
      refine mul_le_mul_of_nonneg_left ?_ hb
      rw [hlogeBn]
      linarith
    rw [hM]
    linarith
  have hint2 := int_bound r a b B c M (fun ε =>
    if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
      ENNReal.ofReal (Real.sqrt (Real.log
        (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ)))))
    hr hMpos hMb (by
      intro ε hε hε2
      obtain ⟨hfin, hlog⟩ := hent ε hε hε2
      rw [Real.log_div hB0.ne' hε.ne'] at hlog
      set N := (coverNum ε (profileClass n p Cn)).toNat with hN
      have hN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
      refine ⟨by linarith, ?_⟩
      rw [if_neg hfin]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
        linarith
      have hA : 0 < (admissible n m).card :=
        Finset.card_pos.2 ⟨Finset.univ, by simp [admissible]⟩
      have hA2 : ((admissible n m).card : ℝ) ≤ 2 ^ n := by
        have : (admissible n m).card ≤ 2 ^ n := by
          refine (Finset.card_le_univ _).trans ?_
          rw [Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast this
      have hAr : (0:ℝ) < (admissible n m).card := by exact_mod_cast hA
      have hNr : (0:ℝ) < N := by exact_mod_cast h0
      rw [Real.log_mul (by positivity) hNr.ne', Real.log_mul (by norm_num) hAr.ne']
      have h4 := Real.log_le_log hAr hA2
      rw [Real.log_pow] at h4
      have h5 : c = (n:ℝ) * Real.log 2 + Real.log 2 := by rw [hc]; ring
      linarith)
  refine (add_le_add (mul_le_mul_right hint2 (ENNReal.ofReal C)) le_rfl).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QPSpinProfile.Dev.C27
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T12

open Matrix MeasureTheory QPSpinProfile
open scoped ComplexOrder

theorem pm_herm (a : Fin 4) (x y : Fin 2) : star (pauliMat a y x) = pauliMat a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauliMat]

theorem pm_sq (a : Fin 4) (x z : Fin 2) :
    ∑ y, pauliMat a x y * pauliMat a y z = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [pauliMat, Fin.sum_univ_two, Matrix.one_apply]

theorem mat_herm {n p : ℕ} (P : PauliString n p) : P.mat.IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, PauliString.mat, of_apply]
  rw [star_prod]
  exact Finset.prod_congr rfl fun i _ => pm_herm _ _ _

theorem mat_sq {n p : ℕ} (P : PauliString n p) : P.mat * P.mat = 1 := by
  ext x z
  simp only [mul_apply, PauliString.mat, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (P.1 i) (x i) b * pauliMat (P.1 i) b (z i))]
  simp only [pm_sq]
  rw [Finset.prod_boole, one_apply]
  simp [funext_iff]

/-- trace of a product of positive semidefinite matrices is nonnegative -/
theorem trace_mul_nonneg {d : Type} [Fintype d] [DecidableEq d] (M ρ : Matrix d d ℂ)
    (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (trace (M * ρ)).re := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d d ℂ, ρ = Bᴴ * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact (CStarAlgebra.nonneg_iff_eq_star_mul_self).1 hρ.nonneg
  rw [hB, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  exact (Complex.le_def.1 this).1

theorem abs_profile_le (n p : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (P : PauliString n p) : |profile p ρ P| ≤ 1 := by
  have key : ∀ M : Matrix (Qubits n) (Qubits n) ℂ, Mᴴ = M → M * M = 1 → 0 ≤ (trace ((1 - M) * ρ)).re := by
    intro M hh hs
    have h : (1 - M).PosSemidef := by
      have e : (1 - M) = (1/2 : ℝ) • ((1 - M)ᴴ * (1 - M)) := by
        rw [conjTranspose_sub, conjTranspose_one, hh]
        have : (1 - M) * (1 - M) = (1 - M) + (1 - M) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hs, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one]
          abel
        rw [this, ← two_smul ℝ (1 - M), smul_smul]
        norm_num
      rw [e]
      exact (posSemidef_conjTranspose_mul_self (1 - M)).smul (by norm_num : (0:ℝ) ≤ 1/2)
    exact trace_mul_nonneg _ _ h hρ.1
  have h1 := key P.mat (mat_herm P).eq (mat_sq P)
  have h2 := key (-P.mat) (by rw [conjTranspose_neg, (mat_herm P).eq]) (by rw [neg_mul_neg, mat_sq])
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, hρ.2, Complex.sub_re, Complex.one_re] at h1
  rw [sub_neg_eq_add, Matrix.add_mul, trace_add, Matrix.one_mul, hρ.2, Complex.add_re,
    Complex.one_re] at h2
  unfold profile
  rw [abs_le]
  constructor <;> linarith

theorem energy_sum {n p : ℕ} (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    energy ρ g = (Real.sqrt (n.choose p : ℝ))⁻¹ * ∑ P : PauliString n p, g P * profile p ρ P := by
  unfold energy hamiltonian
  rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem maxEnergy_meas (n p : ℕ) (C : Set (Matrix (Qubits n) (Qubits n) ℂ)) (hne : C.Nonempty)
    (hC : ∀ ρ ∈ C, WildeQIT.IsDensityOperator ρ) : Measurable (maxEnergy n p C) := by
  have : Nonempty C := hne.to_subtype
  have e : maxEnergy n p C = fun g => ⨆ ρ : C, energy (ρ : Matrix (Qubits n) (Qubits n) ℂ) g := by
    funext g
    exact sSup_image'
  rw [e]
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_ciSup (fun g => ?_) (fun ρ => ?_))
  · refine ⟨(Real.sqrt (n.choose p : ℝ))⁻¹ * ∑ P : PauliString n p, |g P|, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    dsimp only
    rw [energy_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_profile_le n p _ (hC _ ρ.2) P)
  · refine Continuous.lowerSemicontinuous ?_
    rw [show energy (ρ : Matrix (Qubits n) (Qubits n) ℂ) = (_ : (PauliString n p → ℝ) → ℝ)
      from funext (energy_sum (ρ : Matrix (Qubits n) (Qubits n) ℂ))]
    exact continuous_const.mul (continuous_finsetSum _ fun P _ =>
      (continuous_apply P).mul continuous_const)

end QPSpinProfile.Dev.T12
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T12

open MeasureTheory Filter Topology QPSpinProfile

theorem cover_anti {n p : ℕ} (ε ε' : ℝ) (h : ε' ≤ ε) (A : Set (PauliString n p → ℝ)) :
    coverNum ε A ≤ coverNum ε' A := by
  unfold coverNum
  refine le_iInf fun s => le_iInf fun hs => iInf_le_of_le s (iInf_le_of_le ?_ le_rfl)
  refine hs.trans (Set.iUnion₂_mono fun c _ f hf => ?_)
  exact le_trans (α := ℝ) hf h

theorem quad (L : ℝ) (hL : 0 ≤ L) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∃ c : ℝ, 0 < c ∧
      ∀ (Cl : (n : ℕ) → Set (Matrix (Qubits n) (Qubits n) ℂ)) (a b B : ℕ → ℝ),
        (∀ n, (Cl n).Nonempty) → (∀ n, ∀ ρ ∈ Cl n, WildeQIT.IsDensityOperator ρ) →
        (∀ n : ℕ, p ≤ n → 0 ≤ a n ∧ 0 ≤ b n ∧ 1 ≤ B n) →
        (∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
          coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
          Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
            ≤ a n + b n * Real.log (B n / ε)) →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
          (a n + b n * Real.log (Real.exp 1 * B n * n)) / (n : ℝ) ^ 2 ≤ L + δ) →
        Tendsto (fun n : ℕ => gaussMeasure n p
          {g | c * Real.sqrt n ≤ deltaOpt n p (Cl n) g}) atTop (𝓝 1) := by
  obtain ⟨C, hC, h27⟩ := corollary_2_7
  obtain ⟨C8, hC8, h28⟩ := lemma_2_8
  obtain ⟨c0, hc0, h29⟩ := lemma_2_9
  set A := L + 1 with hAdef
  have hA : 0 < A := by linarith
  set y : ℝ := Real.sqrt 2 / Real.sqrt 3 with hy
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := by positivity
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := (div_lt_one h3pos).2 h23
  set z : ℝ := Real.sqrt y with hz
  have hz0 : 0 < z := Real.sqrt_pos.2 hy0
  have hz1 : z < 1 := by
    rw [hz, Real.sqrt_lt' one_pos]
    simpa using hy1
  set w : ℝ := (Real.sqrt 3)⁻¹ with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]; norm_num)
  have T1 : Tendsto (fun p : ℕ => (C * (Real.sqrt A + 1)) * ((p:ℝ) ^ 3 * z ^ p)
      + C8 * ((p:ℝ) ^ 2 * w ^ p)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hz0.le hz1).const_mul
      (C * (Real.sqrt A + 1))
    have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hw0.le hw1).const_mul C8
    simpa using h1.add h2
  have T2 : Tendsto (fun p : ℕ => y ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hy0.le hy1
  have hev : ∀ᶠ p : ℕ in atTop, 3 ≤ p ∧ y ^ p < 1 / 2 ∧
      (C * (Real.sqrt A + 1)) * ((p:ℝ) ^ 3 * z ^ p) + C8 * ((p:ℝ) ^ 2 * w ^ p) ≤ c0 / 4 := by
    filter_upwards [eventually_ge_atTop 3, T2.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
      T1.eventually_le_const (show (0:ℝ) < c0 / 4 by positivity)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 hev
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨hp3, hα2, hsmall⟩ := hp₀ p hp
  have hp2 : 2 ≤ p := by omega
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  set R := Real.sqrt 3 ^ p with hR
  have hRpos : 0 < R := pow_pos h3pos _
  set q := R / p with hq
  have hqpos : 0 < q := by positivity
  set α := y ^ p with hαdef
  have hα : 0 < α := pow_pos hy0 _
  set K := C * (Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt A / Real.sqrt α
                + Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * α)) with hK
  set Lg := Real.sqrt (Real.log (Real.exp 1 * p)) with hLg
  -- smallness of K and of the product-state energy relative to q
  have hKL : K + C8 * Lg ≤ c0 / 4 * q := by
    have hzsq : z ^ 2 = y := Real.sq_sqrt hy0.le
    have hsα : Real.sqrt α = z ^ p := by
      have e : α = (z ^ p) ^ 2 := by
        rw [hαdef, ← pow_mul, mul_comm, pow_mul, hzsq]
      rw [e, Real.sqrt_sq (by positivity)]
    have h2R : Real.sqrt 2 ^ p = (z ^ p) ^ 2 * R := by
      have e : Real.sqrt 2 = z ^ 2 * Real.sqrt 3 := by
        rw [hzsq, hy, div_mul_cancel₀ _ h3pos.ne']
      rw [e, mul_pow, hR, ← pow_mul, ← pow_mul, mul_comm 2 p]
    have h32 : (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (p:ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (p:ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hpp : (p:ℝ) ≤ p ^ 2 := le_self_pow₀ hp1 two_ne_zero
    have hsp : Real.sqrt p ≤ p := by
      rw [Real.sqrt_le_left hp0.le]
      exact hpp
    have hzp : 0 < z ^ p := pow_pos hz0 _
    have t1 : Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt A / Real.sqrt α
        ≤ R * (Real.sqrt A * ((p:ℝ) ^ 2 * z ^ p)) := by
      have e : Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt A / Real.sqrt α
          = R * (Real.sqrt A * ((p : ℝ) ^ ((3 : ℝ) / 2) * z ^ p)) := by
        rw [hsα, h2R]
        field_simp
      rw [e]
      gcongr
    have t2 : R * Real.sqrt ((p : ℝ) * α) ≤ R * ((p:ℝ) ^ 2 * z ^ p) := by
      rw [Real.sqrt_mul hp0.le, hsα]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsp.trans hpp) hzp.le) hRpos.le
    have hK2 : K ≤ (C * (Real.sqrt A + 1)) * ((p:ℝ) ^ 3 * z ^ p) * q := by
      have e : (C * (Real.sqrt A + 1)) * ((p:ℝ) ^ 3 * z ^ p) * q
          = C * (R * (Real.sqrt A * ((p:ℝ) ^ 2 * z ^ p)) + R * ((p:ℝ) ^ 2 * z ^ p)) := by
        rw [hq]
        field_simp
      rw [e, hK]
      exact mul_le_mul_of_nonneg_left (add_le_add t1 t2) hC.le
    have hLp : Lg ≤ p := by
      rw [hLg, Real.sqrt_le_left hp0.le, Real.log_mul (Real.exp_ne_zero 1) hp0.ne', Real.log_exp]
      have := Real.log_le_sub_one_of_pos hp0
      linarith only [this, hpp]
    have hL2 : C8 * Lg ≤ C8 * ((p:ℝ) ^ 2 * w ^ p) * q := by
      have e : C8 * ((p:ℝ) ^ 2 * w ^ p) * q = C8 * p := by
        have h1 : w ^ p * R = 1 := by
          rw [hR, ← mul_pow, hw, inv_mul_cancel₀ h3pos.ne', one_pow]
        have h2 : C8 * ((p:ℝ) ^ 2 * w ^ p) * q = C8 * p * (w ^ p * R) := by
          rw [hq]
          field_simp
        rw [h2, h1, mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_left hLp hC8.le
    have := mul_le_mul_of_nonneg_right hsmall hqpos.le
    rw [add_mul] at this
    linarith
  set η := c0 * q / 8 with hη
  have hηpos : 0 < η := by positivity
  refine ⟨c0 * q / 2, by positivity, ?_⟩
  intro Cl a b B hne hd hab hent hlim
  set a' : ℕ → ℝ := fun n => if p ≤ n then a n else 0 with ha'
  set b' : ℕ → ℝ := fun n => if p ≤ n then b n else 0 with hb'
  set B' : ℕ → ℝ := fun n => if p ≤ n then 2 * B n else 1 with hB'
  have h1 : ∀ n, 0 ≤ a' n := fun n => by
    simp only [ha']; split_ifs with h
    · exact (hab n h).1
    · exact le_rfl
  have h2 : ∀ n, 0 ≤ b' n := fun n => by
    simp only [hb']; split_ifs with h
    · exact (hab n h).2.1
    · exact le_rfl
  have h3 : ∀ n, 1 ≤ B' n := fun n => by
    simp only [hB']; split_ifs with h
    · have := (hab n h).2.2
      linarith
    · exact le_rfl
  have h4 : ∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
        Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
          ≤ a' n + b' n * Real.log (B' n / ε) := by
    intro n hn ε hε hε1
    obtain ⟨hfin, hlog⟩ := hent n hn (ε / 2) (by positivity) (by linarith)
    have hle := cover_anti ε (ε / 2) (by linarith) (profileClass n p (Cl n))
    have hfin' : coverNum ε (profileClass n p (Cl n)) ≠ ⊤ := ne_top_of_le_ne_top hfin hle
    refine ⟨hfin', ?_⟩
    have hnat := ENat.toNat_le_toNat hle hfin
    have hmono : Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
        ≤ Real.log ((coverNum (ε / 2) (profileClass n p (Cl n))).toNat : ℝ) := by
      rcases Nat.eq_zero_or_pos (coverNum ε (profileClass n p (Cl n))).toNat with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hnat)
    simp only [ha', hb', hB', if_pos hn]
    have e : 2 * B n / ε = B n / (ε / 2) := by field_simp
    rw [e]
    exact hmono.trans hlog
  have h5 : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        (a' n + b' n * Real.log (Real.exp 1 * B' n * n)) / (n : ℝ) ^ 2 ≤ A + δ := by
    intro δ hδ
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim (1/2) (by norm_num), eventually_ge_atTop p,
      hlogn.eventually_ge_atTop (Real.log 2 * (2 * L + 1))] with n hl hn hlg
    obtain ⟨ha, hb, hB⟩ := hab n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0:ℝ) < n := by linarith
    have hB0 : 0 < B n := by linarith
    have e1 : Real.log (Real.exp 1 * B n * n) = 1 + Real.log (B n) + Real.log n := by
      rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero 1) hB0.ne') hn0.ne',
        Real.log_mul (Real.exp_ne_zero 1) hB0.ne', Real.log_exp]
    have e2 : Real.log (Real.exp 1 * (2 * B n) * n)
        = Real.log (Real.exp 1 * B n * n) + Real.log 2 := by
      have : Real.exp 1 * (2 * B n) * n = (Real.exp 1 * B n * n) * 2 := by ring
      rw [this, Real.log_mul (by positivity) (by norm_num)]
    simp only [ha', hb', hB', if_pos hn]
    rw [e2]
    set G := a n + b n * Real.log (Real.exp 1 * B n * n) with hG
    have hbG : b n * Real.log n ≤ G := by
      have : b n * Real.log n ≤ b n * Real.log (Real.exp 1 * B n * n) := by
        refine mul_le_mul_of_nonneg_left ?_ hb
        rw [e1]
        have := Real.log_nonneg hB
        linarith
      linarith
    have hG0 : 0 ≤ G := le_trans (mul_nonneg hb (Real.log_nonneg hn1)) hbG
    have hn2 : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hn2] at hl
    have hkey : b n * Real.log 2 * (2 * L + 1) ≤ G := by
      have := mul_le_mul_of_nonneg_left hlg hb
      rw [mul_assoc]
      exact this.trans hbG
    have hbl : b n * Real.log 2 ≤ (n:ℝ) ^ 2 / 2 := by
      have h2L : 0 < 2 * L + 1 := by linarith
      refine le_of_mul_le_mul_right ?_ h2L
      have : (n:ℝ) ^ 2 / 2 * (2 * L + 1) = (L + 1 / 2) * (n:ℝ) ^ 2 := by ring
      rw [this]
      exact hkey.trans hl
    have e3 : a n + b n * (Real.log (Real.exp 1 * B n * n) + Real.log 2) = G + b n * Real.log 2 := by
      rw [hG]; ring
    rw [e3, div_le_iff₀ hn2, hAdef]
    have := mul_nonneg hδ.le hn2.le
    have e4 : (L + 1 + δ) * (n:ℝ) ^ 2 = (L + 1 / 2) * (n:ℝ) ^ 2 + (n:ℝ) ^ 2 / 2 + δ * (n:ℝ) ^ 2 := by
      ring
    linarith only [e4, this, hl, hbl]
  have main := (h27 p Cl a' b' B' A hp2 hne hd h1 h2 h3 h4 hA h5 α hα hα2).2 η hηpos
  have h9 := h29 p hp3
  have hprob : ∀ n, IsProbabilityMeasure (gaussMeasure n p) := fun n => by
    unfold gaussMeasure; infer_instance
  have hunit : ∀ (n : ℕ) (S : Set (PauliString n p → ℝ)), MeasurableSet S →
      gaussMeasure n p Sᶜ = 1 - gaussMeasure n p S := fun n S hS => by
    have := hprob n
    exact prob_compl_eq_one_sub hS
  -- the three bad events
  have hdens : ∀ n : ℕ, {ρ : Matrix (Qubits n) (Qubits n) ℂ | WildeQIT.IsDensityOperator ρ}.Nonempty :=
    fun n => (hne n).imp fun ρ h => hd n ρ h
  set S1 : (n : ℕ) → Set (PauliString n p → ℝ) := fun n =>
    {g | maxEnergy n p (Cl n) g ≤ maxEnergy n p (prodStates n) g + (K + η) * Real.sqrt n} with hS1
  set S2 : (n : ℕ) → Set (PauliString n p → ℝ) := fun n =>
    {g | C8 * Real.sqrt (n * Real.log (Real.exp 1 * p)) + η * Real.sqrt n
      < maxEnergy n p (prodStates n) g} with hS2
  set S3 : (n : ℕ) → Set (PauliString n p → ℝ) := fun n =>
    {g | c0 * Real.sqrt 3 ^ p / p ≤ lambdaMax n p g / Real.sqrt n} with hS3
  have m1 : ∀ n, MeasurableSet (S1 n) := fun n =>
    measurableSet_le (maxEnergy_meas n p _ (hne n) (hd n))
      ((maxEnergy_meas n p _ (Dev.C27.prod_ne n) (Dev.C27.prod_dens n)).add_const _)
  have m3 : ∀ n, MeasurableSet (S3 n) := fun n => by
    have hm : Measurable (lambdaMax n p) :=
      maxEnergy_meas n p {ρ | WildeQIT.IsDensityOperator ρ} (hdens n) (fun _ h => h)
    exact measurableSet_le measurable_const (hm.div_const _)
  have t1 : Tendsto (fun n => gaussMeasure n p (S1 n)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ENNReal)) (f := atTop)) main
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun n => (hunit n _ (m1 n)).symm
  have t3 : Tendsto (fun n => gaussMeasure n p (S3 n)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ENNReal)) (f := atTop)) h9
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun n => (hunit n _ (m3 n)).symm
  have t2 : Tendsto (fun n => gaussMeasure n p (S2 n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(η ^ 2 / 2) * n))) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => Real.exp (-(η ^ 2 / 2) * n)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
          tendsto_natCast_atTop_atTop
      simpa using ENNReal.tendsto_ofReal h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop p, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have h := (h28 n p hp2 hn).2.2 (η * Real.sqrt n) (by
      have := Real.sqrt_pos.2 hn0
      positivity)
    have e : -(η * Real.sqrt n) ^ 2 / 2 = -(η ^ 2 / 2) * n := by
      rw [mul_pow, Real.sq_sqrt hn0.le]; ring
    rw [e] at h
    exact h
  have tsum : Tendsto (fun n => 1 - (gaussMeasure n p (S1 n)ᶜ + gaussMeasure n p (S2 n)
      + gaussMeasure n p (S3 n)ᶜ)) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ENNReal)) (f := atTop))
      ((t1.add t2).add t3) (Or.inl ENNReal.one_ne_top)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tsum tendsto_const_nhds ?_
    (Eventually.of_forall fun n => by
      have := hprob n
      exact prob_le_one)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have := hprob n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set T := {g | c0 * q / 2 * Real.sqrt n ≤ deltaOpt n p (Cl n) g} with hT
  have hsub : Tᶜ ⊆ (S1 n)ᶜ ∪ S2 n ∪ (S3 n)ᶜ := by
    intro g hg
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have d1 : maxEnergy n p (Cl n) g ≤ maxEnergy n p (prodStates n) g + (K + η) * Real.sqrt n :=
      not_not.1 c1
    have d2 : maxEnergy n p (prodStates n) g
        ≤ C8 * Real.sqrt (n * Real.log (Real.exp 1 * p)) + η * Real.sqrt n := le_of_not_gt c2
    have d3 : c0 * Real.sqrt 3 ^ p / p ≤ lambdaMax n p g / Real.sqrt n := not_not.1 c3
    apply hg
    change c0 * q / 2 * Real.sqrt n ≤ lambdaMax n p g - maxEnergy n p (Cl n) g
    rw [Real.sqrt_mul hn0.le, ← hLg] at d2
    have e : c0 * Real.sqrt 3 ^ p / p = c0 * q := by rw [hq, hR]; ring
    rw [e, le_div_iff₀ hsn] at d3
    have := mul_le_mul_of_nonneg_right hKL hsn.le
    rw [hη] at d1 d2
    have e5 : c0 * q / 2 * Real.sqrt n = c0 * q * Real.sqrt n - 2 * (c0 * q / 8 * Real.sqrt n)
        - c0 / 4 * q * Real.sqrt n := by ring
    have e6 : (K + c0 * q / 8) * Real.sqrt n + C8 * (Real.sqrt n * Lg)
        = (K + C8 * Lg) * Real.sqrt n + c0 * q / 8 * Real.sqrt n := by ring
    linarith only [e5, e6, this, d1, d2, d3]
  rw [tsub_le_iff_right]
  have h1' : (1:ENNReal) ≤ gaussMeasure n p T + gaussMeasure n p Tᶜ := by
    rw [← measure_univ (μ := gaussMeasure n p), ← Set.union_compl_self T]
    exact measure_union_le _ _
  refine h1'.trans (add_le_add le_rfl ((measure_mono hsub).trans ?_))
  exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

theorem sub (Cl Bl : (n : ℕ) → Set (Matrix (Qubits n) (Qubits n) ℂ))
      (hne : ∀ n, (Cl n).Nonempty) (hd : ∀ n, ∀ ρ ∈ Cl n, WildeQIT.IsDensityOperator ρ)
      (hBne : ∀ n, (Bl n).Nonempty) (hBd : ∀ n, ∀ σ ∈ Bl n, WildeQIT.IsDensityOperator σ)
      (hbench : IsConditioningBenchmark Bl Cl)
      (p : ℕ) (hp : 2 ≤ p) (a b B : ℕ → ℝ)
      (hab : ∀ n : ℕ, p ≤ n → 0 ≤ a n ∧ 0 ≤ b n ∧ 1 ≤ B n)
      (hent : ∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
          coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
          Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
            ≤ a n + b n * Real.log (B n / ε))
      (hlim : Tendsto (fun n : ℕ => (a n + b n * Real.log (Real.exp 1 * B n * n)) / (n : ℝ) ^ 2)
          atTop (𝓝 0)) :
        Tendsto (fun n : ℕ => ∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n)
          ∂(gaussMeasure n p)) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => gaussMeasure n p
          {g | ε ≤ deltaRef n p (Cl n) (Bl n) g / Real.sqrt n}) atTop (𝓝 0) := by
  obtain ⟨C1, hC1, hcore⟩ := Dev.C27.core
  set R := Real.sqrt 3 ^ p with hR
  have hRpos : 0 < R := pow_pos (by positivity) _
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have first : Tendsto (fun n : ℕ => ∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n)
          ∂(gaussMeasure n p)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro τ hτ
    obtain ⟨t, ht0, htτ⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ τ := by
      rcases eq_or_ne τ ⊤ with h | h
      · exact ⟨1, one_pos, h ▸ le_top⟩
      · exact ⟨τ.toReal, ENNReal.toReal_pos hτ.ne' h, (ENNReal.ofReal_toReal h).le⟩
    set D := C1 * R * Real.sqrt p with hD
    have hDpos : 0 < D := by
      have := Real.sqrt_pos.2 hp0
      positivity
    set α : ℝ := min (1 / 4) ((t / (2 * D)) ^ 2) with hαdef
    have hα : 0 < α := lt_min (by norm_num) (by positivity)
    have hα4 : α ≤ 1 / 4 := min_le_left _ _
    have hDα : D * Real.sqrt α ≤ t / 2 := by
      have h1 : Real.sqrt α ≤ t / (2 * D) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hDpos.le
      have e : D * (t / (2 * D)) = t / 2 := by field_simp
      linarith
    obtain ⟨K0, N, hK⟩ := hbench p hp α hα (by linarith)
    set K := max K0 1 with hKdef
    have hK1 : 1 ≤ K := le_max_right _ _
    have hKpos : 0 < K := by linarith
    set r : ℕ → ℝ := fun n => Real.sqrt (K / n) with hr
    set m : ℕ → ℕ := fun n => ⌊α * n⌋₊ with hm
    set M : ℕ → ℝ := fun n =>
      a n + b n * Real.log (Real.exp 1 * B n * n) + ((n:ℝ) + 1) * Real.log 2 with hM
    have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hMlim : Tendsto (fun n => M n / (n:ℝ) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnat
      have h2 : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹ + (n:ℝ)⁻¹ ^ 2) * Real.log 2) atTop (𝓝 0) := by
        simpa using (hinv.add (hinv.pow 2)).mul_const (Real.log 2)
      have h3 := hlim.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n:ℝ) ≠ 0 := by
        have : (0:ℝ) < n := by exact_mod_cast hn
        exact this.ne'
      simp only [hM]
      field_simp
    set E := 2 * C1 * Real.sqrt K with hE
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
    have hEpos : 0 < E := by positivity
    have hT1lim : Tendsto (fun n => E * Real.sqrt (M n / (n:ℝ) ^ 2)) atTop (𝓝 0) := by
      have h := (hMlim.sqrt).const_mul E
      simpa using h
    filter_upwards [hT1lim.eventually_le_const (show 0 < t / 2 by positivity),
      eventually_ge_atTop (max N (max (2 * p) 1)), hnat.eventually_gt_atTop (4 * K)]
      with n hT1 hn hnK
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2p : 2 * p ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hpn : p ≤ n := by omega
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hn1r : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hmle : (m n : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hmn : m n ≤ n - p := by
      have h5 : (m n : ℝ) ≤ ((n - p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hpn]
        have h6 : (2 * (p:ℝ)) ≤ n := by exact_mod_cast hn2p
        have h7 : α * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right hα4 (by positivity)
        linarith
      exact_mod_cast h5
    have hrpos : 0 < r n := Real.sqrt_pos.2 (by positivity)
    have h2r : 2 * r n < 1 := by
      have h1 : r n < 1 / 2 := by
        simp only [hr]
        rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hn0]
        linarith
      linarith
    have h2rn : 1 ≤ 2 * r n * n := by
      have h1 : (n:ℝ)⁻¹ ≤ r n := by
        simp only [hr]
        apply Real.le_sqrt_of_sq_le
        rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hn0]
        have h2 : (n:ℝ) ≤ n ^ 2 := by nlinarith
        have h3 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg (n:ℝ))
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
      rw [inv_mul_cancel₀ hn0.ne'] at h2
      linarith
    have happ : ∀ ρ ∈ Cl n, ∃ J ∈ admissible n (m n), ∃ σ ∈ convexHull ℝ (Bl n),
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r n := by
      intro ρ hρ
      obtain ⟨J, hJ, σ, hσ, hs⟩ := hK n hnN ρ hρ
      refine ⟨J, ?_, σ, hσ, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        refine Nat.le_floor ?_
        have h1 : (Finset.univ \ J).card + J.card = n := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_univ,
            Fintype.card_fin]
        have h2 : (((Finset.univ \ J).card : ℕ) : ℝ) + (J.card : ℝ) = n := by exact_mod_cast h1
        linarith
      · unfold profileNorm
        simp only [hr]
        refine Real.sqrt_le_sqrt ?_
        have e : ∑ P : PauliString n p, coordProj J (profile p ρ - profile p σ) P ^ 2
            = ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp ⊆ J),
              (profile p ρ P - profile p σ P) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun P _ => ?_
          unfold coordProj
          split_ifs
          · rfl
          · ring
        rw [e]
        exact hs.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn0.le)
    obtain ⟨ha, hb, hB⟩ := hab n hpn
    obtain ⟨hI, _, _⟩ := hcore n p (m n) (Cl n) (Bl n) (r n) (a n) (b n) (B n) hp hpn hmn hrpos h2rn
      (hne n) (hd n) (hBne n) (hBd n) happ ha hb hB
      (fun ε hε h => hent n hpn ε hε (lt_of_le_of_lt h h2r))
    have e : ∀ g, ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n)
        = ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g) * ENNReal.ofReal (Real.sqrt n)⁻¹ := by
      intro g
      rw [div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity)]
    simp only [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left hI _).trans (le_trans ?_ htτ)
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change C1 * (2 * r n * Real.sqrt (M n) + R * Real.sqrt ((p : ℝ) * m n)) * (Real.sqrt n)⁻¹ ≤ t
    have hT2 : Real.sqrt ((p:ℝ) * m n) ≤ Real.sqrt p * Real.sqrt α * Real.sqrt n := by
      rw [← Real.sqrt_mul hp0.le, ← Real.sqrt_mul (by positivity), mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmle hp0.le)
    have h1 : C1 * (2 * r n * Real.sqrt (M n)) * (Real.sqrt n)⁻¹
        = E * Real.sqrt (M n / (n:ℝ) ^ 2) := by
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn0.le]
      simp only [hr]
      rw [Real.sqrt_div hKpos.le, hE]
      have h3 : C1 * (2 * (Real.sqrt K / Real.sqrt n) * Real.sqrt (M n)) * (Real.sqrt n)⁻¹
          = 2 * C1 * Real.sqrt K * (Real.sqrt (M n) / (Real.sqrt n * Real.sqrt n)) := by
        field_simp
      rw [h3, h2]
    have h4 : C1 * (R * Real.sqrt ((p : ℝ) * m n)) * (Real.sqrt n)⁻¹ ≤ D * Real.sqrt α := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsn]
      have := mul_le_mul_of_nonneg_left hT2 (mul_nonneg hC1.le hRpos.le)
      rw [hD]
      linarith
    rw [mul_add, add_mul, h1]
    linarith
  refine ⟨first, fun ε hε => ?_⟩
  have hup : Tendsto (fun n : ℕ => (∫⁻ g, ENNReal.ofReal
      (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n) ∂(gaussMeasure n p)) / ENNReal.ofReal ε)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const first (b := ENNReal.ofReal ε)
      (Or.inr (ENNReal.ofReal_pos.2 hε).ne')
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  have hm : Measurable (fun g => ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    exact ((maxEnergy_meas n p _ (hne n) (hd n)).sub
      (maxEnergy_meas n p _ (hBne n) (hBd n))).max measurable_const
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hε).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono ?_) _)
    (mul_meas_ge_le_lintegral₀ hm.aemeasurable (ENNReal.ofReal ε))
  intro g hg
  exact ENNReal.ofReal_le_ofReal hg

end QPSpinProfile.Dev.T12

namespace QPSpinProfile

open MeasureTheory Filter Topology

theorem chk_theorem_1_2 :
    (∀ L : ℝ, 0 ≤ L → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∃ c : ℝ, 0 < c ∧
      ∀ (Cl : (n : ℕ) → Set (Matrix (Qubits n) (Qubits n) ℂ)) (a b B : ℕ → ℝ),
        (∀ n, (Cl n).Nonempty) → (∀ n, ∀ ρ ∈ Cl n, WildeQIT.IsDensityOperator ρ) →
        (∀ n : ℕ, p ≤ n → 0 ≤ a n ∧ 0 ≤ b n ∧ 1 ≤ B n) →
        (∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
          coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
          Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
            ≤ a n + b n * Real.log (B n / ε)) →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
          (a n + b n * Real.log (Real.exp 1 * B n * n)) / (n : ℝ) ^ 2 ≤ L + δ) →
        Tendsto (fun n : ℕ => gaussMeasure n p
          {g | c * Real.sqrt n ≤ deltaOpt n p (Cl n) g}) atTop (𝓝 1)) ∧
    (∀ (Cl Bl : (n : ℕ) → Set (Matrix (Qubits n) (Qubits n) ℂ)),
      (∀ n, (Cl n).Nonempty) → (∀ n, ∀ ρ ∈ Cl n, WildeQIT.IsDensityOperator ρ) →
      (∀ n, (Bl n).Nonempty) → (∀ n, ∀ σ ∈ Bl n, WildeQIT.IsDensityOperator σ) →
      IsConditioningBenchmark Bl Cl →
      ∀ p : ℕ, 2 ≤ p → ∀ (a b B : ℕ → ℝ),
        (∀ n : ℕ, p ≤ n → 0 ≤ a n ∧ 0 ≤ b n ∧ 1 ≤ B n) →
        (∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
          coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
          Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ)
            ≤ a n + b n * Real.log (B n / ε)) →
        Tendsto (fun n : ℕ => (a n + b n * Real.log (Real.exp 1 * B n * n)) / (n : ℝ) ^ 2)
          atTop (𝓝 0) →
        Tendsto (fun n : ℕ => ∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (Bl n) g / Real.sqrt n)
          ∂(gaussMeasure n p)) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => gaussMeasure n p
          {g | ε ≤ deltaRef n p (Cl n) (Bl n) g / Real.sqrt n}) atTop (𝓝 0)) :=
  ⟨Dev.T12.quad, Dev.T12.sub⟩

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_theorem_1_2 := @QPSpinProfile.chk_theorem_1_2
