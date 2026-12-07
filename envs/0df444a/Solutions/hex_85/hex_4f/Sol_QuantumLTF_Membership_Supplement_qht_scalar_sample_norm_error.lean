-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:35:19.194359+00:00
-- url     : https://prove2.me/submissions/00d5d8af-209b-42b8-976a-5cd54f561a95

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_37.hex_ed.Thm_QuantumLTF_Membership_Supplement_midpoint_chain_second_derivative
import Theorems.hex_d5.hex_f2.Thm_QuantumLTF_Membership_Supplement_qht_density_second_derivative

import Theorems.hex_11.hex_8b.Thm_section5_hermite_position_energy
import Theorems.hex_c2.hex_1e.Thm_section5_position_moment_tail

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership.Supplement
open MeasureTheory Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem hermite_eq (k : ℕ) (x : ℝ) : hermiteFn k x = h1D k x := by
  simp [hermiteFn,h1D,Hpoly,Polynomial.aeval_def,Polynomial.eval_map,div_eq_mul_inv,mul_comm]

private theorem coordinate_mass (q k : ℕ) (z : Qubits q) :
    ‖discreteHermiteKet q k z‖^2 =
      gridSpacing (2^q)*(section5_hermite_wave k (scalarGrid z))^2 := by
  let M : ℝ := (2:ℝ)^q
  let x := scalarGrid z
  have hm : 0 < M := by dsimp [M]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : ((2/M)^(1/4:ℝ))^2 = Real.sqrt (2/M) := by
    rw [pow_two, ← Real.rpow_add (by positivity : 0 < 2/M), Real.sqrt_eq_rpow]
    norm_num
  have hcoeff : Real.sqrt (2/M) = gridSpacing (2^q)*(Real.sqrt (2*Real.pi))⁻¹ := by
    unfold gridSpacing
    push_cast
    change Real.sqrt (2/M) = Real.sqrt (4*Real.pi/M)*(Real.sqrt (2*Real.pi))⁻¹
    rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity : 0 ≤ 4*Real.pi/M)]
    congr 1
    field_simp
    ring
  have hexp : (Real.exp (-x^2/4))^2 = Real.exp (-(x^2/2)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change ‖(((2/M)^(1/4:ℝ) * Real.exp (-x^2/4) * hermiteFn k x : ℝ) : ℂ)‖^2 =
    gridSpacing (2^q)*(Real.sqrt (phi x)*h1D k x)^2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,hermite_eq,mul_pow,mul_pow,
    hnorm,hexp,hcoeff,mul_pow,Real.sq_sqrt (phi_pos x).le,phi_def]
  ring

private theorem position (k : ℕ) :
    Integrable (fun x : ℝ => x^2*(section5_hermite_wave k x)^2) ∧
    (∫ x : ℝ, x^2*(section5_hermite_wave k x)^2) ≤ 4*((k:ℝ)+2) := by
  constructor
  · let P : Polynomial ℝ := Polynomial.X^2 *
        ((Polynomial.C (Real.sqrt (k.factorial:ℝ))⁻¹) *
          ((Polynomial.hermite k).map (algebraMap ℤ ℝ)))^2
    have H := integrable_poly_mul_phi P
    refine H.congr (ae_of_all _ fun x => ?_)
    change P.eval x * phi x = x^2*(section5_hermite_wave k x)^2
    rw [pow_two (section5_hermite_wave k x),section5_hermite_wave_product]
    simp only [P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,h1D,Hpoly,Polynomial.aeval_def,Polynomial.eval_map]
    ring
  · classical
    let C : Fin (k+1) → ℝ := Pi.single (Fin.last k) 1
    have hC (x : ℝ) : section5_hermite_series C x = section5_hermite_wave k x := by
      unfold section5_hermite_series
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp [C]
      · intro j _ hj
        simp [C,Pi.single_eq_of_ne hj]
      · simp
    have hsq : (∑ j, (C j)^2) = 1 := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp [C]
      · intro j _ hj
        simp [C,Pi.single_eq_of_ne hj]
      · simp
    have hh := section5_hermite_position_energy C
    norm_num [hC,hsq,Nat.cast_succ,add_assoc] at hh ⊢
    exact hh

theorem solution (q k : ℕ) (hq : 0 < q) :
    |‖discreteHermiteKet q k‖^2 - 1| ≤
      (64*Real.pi+16/Real.pi)*((k:ℝ)+2)/(2:ℝ)^q := by
  let M : ℕ := 2^q
  let h : ℝ := gridSpacing M
  let a : ℝ := -(↑(2^(q-1) : ℕ):ℝ)*h-h/2
  let f (x : ℝ) := (section5_hermite_wave k x)^2
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hx (z : Qubits q) :
      scalarGrid z = a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2 := by
    rw [bitsEquivFin_apply]
    have hz : bitsToNat z = bitsValue z := rfl
    rw [hz]
    unfold scalarGrid a h gridSpacing M
    push_cast
    ring
  have hsum : ‖discreteHermiteKet q k‖^2 = h*(∑ j ∈ Finset.range M, f (a+(j:ℝ)*h+h/2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [coordinate_mass,hx]
    change (∑ z : Qubits q, h*f (a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2)) = _
    rw [Equiv.sum_comp (bitsEquivFin q) (fun j : Fin M => h*f (a+((j:ℕ):ℝ)*h+h/2))]
    rw [Finset.mul_sum]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => h*f (a+(j:ℝ)*h+h/2)) M
  obtain ⟨df,ddf,hf,hd,hdd,hi,hbound,hone⟩ := qht_density_second_derivative k
  have ha : a ≤ a+(M:ℝ)*h := le_add_of_nonneg_right (by positivity)
  have hwhole (g : ℝ → ℝ) (hg : Integrable g) (hn : ∀ x, 0 ≤ g x) :
      (∫ x in a..a+(M:ℝ)*h, g x) ≤ ∫ x, g x := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_le_integral hg (ae_of_all _ hn)
  have hfi : Integrable f := by
    simpa [f,pow_two] using (section5_hermite_wave_integrable_product k k)
  have hsecond := hwhole (fun x => |ddf x|) hi (fun x => abs_nonneg _) |>.trans hbound
  have hm := midpoint_chain_second_derivative f df ddf hf hd hdd a h hh M
  have hsq : h^2 = 4*Real.pi/(M:ℝ) := by
    unfold h gridSpacing
    rw [Real.sq_sqrt (by positivity)]
  have hM : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hM₂ : 2 ≤ (M:ℝ) := by
    have h : 2 ≤ M := by
      dsimp [M]
      exact (show 2^1 ≤ 2^q from Nat.pow_le_pow_right (by decide) hq)
    exact_mod_cast h
  let R : ℝ := h*(M:ℝ)/4
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRpos : 0 < R := by dsimp [R,h,gridSpacing]; positivity
  have hradius : (↑(2^(q-1) : ℕ):ℝ) = (M:ℝ)/2 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    unfold M
    push_cast
    simp [pow_succ]
  have hleft : a ≤ -R := by
    unfold a R
    rw [hradius]
    nlinarith [mul_nonneg hh hM.le]
  have hright : R ≤ a+(M:ℝ)*h := by
    unfold a R
    rw [hradius]
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hM₂)]
  let I := Set.Ioc a (a+(M:ℝ)*h)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hout : Iᶜ ⊆ {x : ℝ | R ≤ |x|} := by
    intro x hx
    by_contra! h
    change ¬ R ≤ |x| at h
    obtain ⟨hl,hr⟩ := abs_lt.mp (lt_of_not_ge h)
    apply hx
    exact ⟨hleft.trans_lt hl,hr.le.trans hright⟩
  obtain ⟨hposi,hpos⟩ := position k
  have hfi' : Integrable (fun x => ‖section5_hermite_wave k x‖^2) := by
    simpa [Real.norm_eq_abs,sq_abs,f] using hfi
  have hposi' : Integrable (fun x => x^2*‖section5_hermite_wave k x‖^2) := by
    simpa [Real.norm_eq_abs,sq_abs] using hposi
  have ht := section5_position_moment_tail (section5_hermite_wave k) R hR hfi' hposi'
  simp only [Real.norm_eq_abs,sq_abs] at ht
  have htail : R^2*(∫ x in Iᶜ, f x) ≤ 4*((k:ℝ)+2) := by
    have hsub :
        (∫ x in Iᶜ, f x) ≤ ∫ x in {x : ℝ | R ≤ |x|}, f x :=
      setIntegral_mono_set hfi.integrableOn (ae_of_all _ fun x => sq_nonneg _)
        (ae_of_all _ hout)
    exact (mul_le_mul_of_nonneg_left hsub (sq_nonneg R)).trans (ht.trans hpos)
  have hone' : (∫ x, f x) = 1 := hone
  have hc : (∫ x in Iᶜ, f x) = 1 - (∫ x in a..a+(M:ℝ)*h, f x) := by
    rw [setIntegral_compl hI hfi,hone',intervalIntegral.integral_of_le ha]
  have hr2 : R^2 = Real.pi*(M:ℝ)/4 := by
    unfold R
    rw [div_pow,mul_pow,hsq]
    field_simp [hM.ne'] <;> ring
  rw [hc,hr2] at htail
  have htail' : 1 - (∫ x in a..a+(M:ℝ)*h, f x) ≤
      (16/Real.pi)*((k:ℝ)+2)/(M:ℝ) := by
    apply (le_div_iff₀ hM).2
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ Real.pi_pos).2 (by nlinarith only [htail])
  have htail₀ : 0 ≤ 1 - (∫ x in a..a+(M:ℝ)*h, f x) := by
    rw [← hc]
    exact integral_nonneg (fun x => sq_nonneg _)
  rw [hsum]
  calc
    _ ≤ |h*(∑ j ∈ Finset.range M, f (a+(j:ℝ)*h+h/2)) -
          (∫ x in a..a+(M:ℝ)*h, f x)| +
          |(∫ x in a..a+(M:ℝ)*h, f x) - 1| := by
        let S := h*(∑ j ∈ Finset.range M, f (a+(j:ℝ)*h+h/2))
        let J := ∫ x in a..a+(M:ℝ)*h, f x
        change |S-1| ≤ |S-J|+|J-1|
        rw [show S-1 = (S-J)+(J-1) by ring]
        exact abs_add_le _ _
    _ ≤ h^2*(16*((k:ℝ)+2)) + (16/Real.pi)*((k:ℝ)+2)/(M:ℝ) := by
      rw [abs_sub_comm (∫ x in a..a+(M:ℝ)*h, f x) 1, abs_of_nonneg htail₀]
      exact add_le_add (hm.trans (mul_le_mul_of_nonneg_left hsecond (sq_nonneg h))) htail'
    _ = _ := by rw [hsq]; unfold M; push_cast; ring
