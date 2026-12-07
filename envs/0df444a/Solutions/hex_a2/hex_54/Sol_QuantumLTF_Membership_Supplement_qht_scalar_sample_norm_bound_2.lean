-- Prove2me | solution 2 for QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T18:04:05.075658+00:00
-- url     : https://prove2.me/submissions/d2131b0d-e286-4cae-90ef-63d7ee8635cb

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_37.hex_ed.Thm_QuantumLTF_Membership_Supplement_midpoint_chain_second_derivative
import Theorems.hex_d5.hex_f2.Thm_QuantumLTF_Membership_Supplement_qht_density_second_derivative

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

private theorem sampled_norm (q k : ℕ) (hq : 0 < q) :
    ‖discreteHermiteKet q k‖^2 ≤ 1 + (64*Real.pi)*((k:ℝ)+2)/(2:ℝ)^q := by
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
  have hff := (hwhole f hfi (fun x => sq_nonneg _)).trans_eq hone
  have hsecond := hwhole (fun x => |ddf x|) hi (fun x => abs_nonneg _) |>.trans hbound
  have hm := midpoint_chain_second_derivative f df ddf hf hd hdd a h hh M
  have hc : ‖discreteHermiteKet q k‖^2 ≤ 1 + h^2*(16*((k:ℝ)+2)) := by
    rw [hsum]
    have hb := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left hsecond (sq_nonneg h)))
    linarith
  apply hc.trans_eq
  have hsq : h^2 = 4*Real.pi/(2:ℝ)^q := by
    unfold h gridSpacing M
    rw [Real.sq_sqrt (by positivity)]
    norm_cast
  rw [hsq]
  ring

theorem solution :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∀ k : Fin D, ‖discreteHermiteKet q k‖^2 ≤ 1 + δ^2/16 := by
  let B : ℝ := 128*Real.pi
  refine ⟨16*B,by dsimp [B]; positivity,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid k
  let M : ℝ := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hDq
    omega
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDp : (D:ℝ) ≤ (D:ℝ)^(9/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (D:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hδbase : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have hδpow : (δ^2)⁻¹ ≤ (1/δ)^(13/4:ℝ) := by
    rw [← inv_pow, ← one_div, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hδbase (by norm_num)
  have hBM : 16*B*(D:ℝ)*(δ^2)⁻¹ ≤ M := by
    calc
      _ ≤ 16*B*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by dsimp [B]; gcongr
      _ ≤ _ := hgrid
  have hfin : B*(D:ℝ)/M ≤ δ^2/16 := by
    apply (div_le_iff₀ hM).2
    have hn : δ^2 ≠ 0 := by positivity
    have he := mul_le_mul_of_nonneg_right hBM (show 0 ≤ δ^2 by positivity)
    rw [mul_assoc, inv_mul_cancel₀ hn, mul_one] at he
    linarith
  have hk : (k.val:ℝ)+2 ≤ 2*(D:ℝ) := by
    have h : (k.val:ℝ)+1 ≤ (D:ℝ) := by exact_mod_cast (show k.val+1 ≤ D by omega)
    linarith
  refine (sampled_norm q k hq).trans (add_le_add (le_refl 1) ?_)
  exact (div_le_div_of_nonneg_right (show (64*Real.pi)*((k.val:ℝ)+2) ≤ B*(D:ℝ) by
    dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]) hM.le).trans hfin
