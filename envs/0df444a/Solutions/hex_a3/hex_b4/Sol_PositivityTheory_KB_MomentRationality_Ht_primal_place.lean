-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.primal_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:08.052895+00:00
-- url     : https://prove2.me/submissions/1784a7be-3fb3-4f5a-a431-b016ce24db69

import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SumSqGe
import Definitions.hex_92.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_PrimalPlace
import Theorems.hex_65.hex_89.Thm_PositivityTheory_KB_MomentRationality_Ht_cinv_vec
import Theorems.hex_07.hex_27.Thm_PositivityTheory_KB_MomentRationality_Ht_inv_upper
import Theorems.hex_d7.hex_16.Thm_PositivityTheory_KB_MomentRationality_Ht_mt_inv_mul
import Theorems.hex_ad.hex_09.Thm_PositivityTheory_KB_MomentRationality_Ht_mt_mul
import Theorems.hex_92.hex_01.Thm_PositivityTheory_KB_MomentRationality_Ht_mulVec_upper
import Theorems.hex_6c.hex_cd.Thm_PositivityTheory_KB_MomentRationality_Ht_single_le_sum_sq
import Theorems.hex_c0.hex_10.Thm_PositivityTheory_KB_MomentRationality_Ht_sum_norm_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution (hN : 1 ≤ N) {g : GL (Fin N) L} {z : InfinitePlace L → ℂ} {c : Sp L N}
    (hc : ∀ w, mt c w = z w • (g : Matrix (Fin N) (Fin N) L).map w.embedding)
    {M : ℝ} {p : Sp L N} (hp : p ∈ Om L N M) {s : Fin N → ℝ} (hs : ∑ i, s i = 0) {k : Sp L N} (hk : k ∈ KS L N)
    (y : Lat L N) {i0 : Fin N} (hgt : ∀ j, i0 < j → (gi g *ᵥ toL y) j = 0) (w : InfinitePlace L) :
    (Real.exp (-s i0) * M⁻¹ * (‖z w‖⁻¹ * ‖w.embedding ((gi g *ᵥ toL y) i0)‖)) ^ 2 ≤
      ∑ i, ‖(mt (c * (p * dg L N s hs * k))⁻¹ w *ᵥ toR y w) i‖ ^ 2 := by
  obtain ⟨hpu, hpM, -, -⟩ := hp
  have hPp : mt p⁻¹ w * mt p w = 1 := mt_inv_mul p w
  obtain ⟨hPu, hPd⟩ := inv_upper (hpu w) hPp
  have hD : mt (dg L N s hs)⁻¹ w = diagonal fun i => ((Real.exp (-s i) : ℝ) : ℂ) := by
    have h1 := mt_inv_mul (dg L N s hs) w
    have h2 : mt (dg L N s hs) w = diagonal fun i => ((Real.exp (s i) : ℝ) : ℂ) := rfl
    rw [h2] at h1
    have h3 : (diagonal fun i => ((Real.exp (s i) : ℝ) : ℂ)) * (diagonal fun i => ((Real.exp (-s i) : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    calc mt (dg L N s hs)⁻¹ w
        = mt (dg L N s hs)⁻¹ w * ((diagonal fun i => ((Real.exp (s i) : ℝ) : ℂ)) *
            (diagonal fun i => ((Real.exp (-s i) : ℝ) : ℂ))) := by rw [h3, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hK : mt k⁻¹ w ∈ unitaryGroup (Fin N) ℂ := by
    have hU := hk w
    have h1 : mt k⁻¹ w * mt k w = 1 := mt_inv_mul k w
    have h2 : mt k⁻¹ w = star (mt k w) := by
      calc mt k⁻¹ w = mt k⁻¹ w * (mt k w * star (mt k w)) := by
            rw [Unitary.mul_star_self_of_mem hU, Matrix.mul_one]
        _ = star (mt k w) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [h2]
    exact Unitary.star_mem hU
  have hQ : mt (c * (p * dg L N s hs * k))⁻¹ w *ᵥ toR y w =
      mt k⁻¹ w *ᵥ (mt (dg L N s hs)⁻¹ w *ᵥ (mt p⁻¹ w *ᵥ (mt c⁻¹ w *ᵥ toR y w))) := by
    simp only [_root_.mul_inv_rev, mt_mul, mulVec_mulVec, Matrix.mul_assoc]
  rw [hQ, sum_norm_unitary hK]
  refine le_trans ?_ (single_le_sum_sq _ i0)
  have hzero : ∀ j, i0 < j → ((z w)⁻¹ • fun a => w.embedding ((gi g *ᵥ toL y) a)) j = 0 := by
    intro j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hgt j hj, map_zero, mul_zero]
  rw [cinv_vec hN hc y w, hD, mulVec_diagonal, mulVec_upper hPu hzero]
  have hne : mt p w i0 i0 ≠ 0 := by
    intro h
    have h1 := hPd i0
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have hpos : 0 < ‖mt p w i0 i0‖ := norm_pos_iff.2 hne
  have hM : 0 < M := lt_of_lt_of_le hpos (hpM w i0 i0)
  have hPi : M⁻¹ ≤ ‖mt p⁻¹ w i0 i0‖ := by
    have h3 : ‖mt p⁻¹ w i0 i0‖ * ‖mt p w i0 i0‖ = 1 := by rw [← norm_mul, hPd i0, norm_one]
    rw [eq_inv_of_mul_eq_one_left h3]
    exact inv_anti₀ hpos (hpM w i0 i0)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_inv]
  have hM' : 0 ≤ M⁻¹ := inv_nonneg.2 hM.le
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_assoc]
  gcongr
end PositivityTheory.KB.MomentRationality.Ht
