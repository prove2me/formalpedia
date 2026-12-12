-- Prove2me | solution 1 for TransducerLCU.blockEncodeLCUOfWeightedCostLe
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T17:48:05.37098+00:00
-- url     : https://prove2.me/submissions/f71accff-7c96-46b6-86af-ee0ed600ca70

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Theorems.hex_74.hex_b6.Thm_TransducerLCU_exactLCUWithPublicOffset

open Matrix
open scoped Matrix.Norms.L2Operator
open TransducerLCU

private theorem lcu_norm_one_le (I : Type) [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  have hid := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at hid
  nlinarith [sq_nonneg (‖(1 : Matrix I I ℂ)‖ - 1)]

private theorem norm_signal_block_le_one {Sys Sig : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    (M : Matrix (Sig × Sys) (Sig × Sys) ℂ) (sig0 : Sig)
    (hM : M ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) :
    ‖blockOf M sig0‖ ≤ 1 := by
  let J : Matrix (Sig × Sys) Sys ℂ := fun i j => if i = (sig0, j) then 1 else 0
  have hJT (i : Sys) (k : Sig × Sys) :
      Jᴴ i k = if k = (sig0, i) then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star (if k = (sig0, i) then (1 : ℂ) else 0) = _
    split_ifs <;> simp
  have hGram : Jᴴ * J = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hJT]
    simp [J, mul_ite, Matrix.one_apply, Finset.sum_ite_eq', eq_comm]
  have hCompress : Jᴴ * M * J = blockOf M sig0 := by
    ext i j
    have hleft (k : Sig × Sys) : (Jᴴ * M) i k = M (sig0, i) k := by
      rw [Matrix.mul_apply]
      simp_rw [hJT, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Matrix.mul_apply]
    simp only [hleft, J, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, blockOf]
  have hJ : ‖J‖ ≤ 1 := by
    have h := calc
      ‖J‖ * ‖J‖ = ‖Jᴴ * J‖ := (Matrix.l2_opNorm_conjTranspose_mul_self J).symm
      _ = ‖(1 : Matrix Sys Sys ℂ)‖ := by rw [hGram]
      _ ≤ 1 := lcu_norm_one_le _
    nlinarith [sq_nonneg (‖J‖ - 1)]
  have hU : ‖M‖ ≤ 1 := by
    have hUnit : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
    have h := calc
      ‖M‖ * ‖M‖ = ‖Mᴴ * M‖ := (Matrix.l2_opNorm_conjTranspose_mul_self M).symm
      _ = ‖(1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)‖ := by rw [hUnit]
      _ ≤ 1 := lcu_norm_one_le _
    nlinarith [sq_nonneg (‖M‖ - 1)]
  rw [← hCompress]
  calc
    ‖Jᴴ * M * J‖ ≤ ‖Jᴴ * M‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Jᴴ‖ * ‖M‖) * ‖J‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg J)
    _ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_one₀ (mul_le_one₀ hJ (norm_nonneg M) hU) (norm_nonneg J) hJ

theorem solution :
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j →
        (∑ j, c j * α j * D.C j) ≤ a →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ D.Cmax ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
              (((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j) := by
  classical
  intro Sys Sig Ix _ _ _ _ _ _ sig0 r D c α a hc hα ha _ hcost
  let w : Ix → ℝ := fun j => c j * α j
  let u : Ix → ℝ := fun j => if D.C j = 0 then 0 else w j
  let t : ℝ := (16 * a)⁻¹
  let B : Matrix Sys Sys ℂ :=
    ∑ j, if D.C j = 0 then (w j : ℂ) • blockOf (D.G j 0) sig0 else 0
  let F : Matrix Sys Sys ℂ := if ‖(t : ℂ) • B‖ ≤ 1 / 2 then (t : ℂ) • B else 0
  have hw (j : Ix) : 0 ≤ w j := mul_nonneg (hc j).le (hα j).le
  have hu (j : Ix) : 0 ≤ u j := by
    by_cases hz : D.C j = 0 <;> simp [u, hz, hw]
  have hmass : ∑ j, u j ≤ a := by
    refine le_trans (Finset.sum_le_sum ?_) hcost
    intro j _
    by_cases hz : D.C j = 0
    · simp [u, hz]
    · have hC : (1 : ℝ) ≤ D.C j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      simpa [u, w, hz] using mul_le_mul_of_nonneg_left hC (hw j)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hta : t * a = 1 / 16 := by
    dsimp [t]
    field_simp [ha.ne']
  have hF : ‖F‖ ≤ 1 / 2 := by
    dsimp only [F]
    split_ifs with h
    · exact h
    · simp
  have hmassScaled : ∑ j, t * u j ≤ 1 / 2 := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ t * a := mul_le_mul_of_nonneg_left hmass ht
      _ ≤ 1 / 2 := by rw [hta]; norm_num
  obtain ⟨circ, hq, hcirc⟩ :=
    exactLCUWithPublicOffset Sys Sig Ix sig0 r D F (fun j => t * u j) hF
      (fun j => mul_nonneg ht (hu j)) hmassScaled
  refine ⟨circ, hq, ?_⟩
  intro P Am hP hAm hA
  let H : Ix → Matrix Sys Sys ℂ := fun j => blockOf (D.U P j) sig0
  let Q : Matrix Sys Sys ℂ := ∑ j, (u j : ℂ) • H j
  have hAm' (j : Ix) : (w j : ℂ) • H j = (c j : ℂ) • Am j := by
    change (w j : ℂ) • blockOf (D.U P j) sig0 = (c j : ℂ) • Am j
    rw [(hAm j).2.2, smul_smul]
    have hαne : (α j : ℂ) ≠ 0 := by exact_mod_cast (hα j).ne'
    congr 1
    push_cast [w]
    field_simp
  have hzero (j : Ix) (hz : D.C j = 0) : H j = blockOf (D.G j 0) sig0 := by
    have hList : List.ofFn (fun k : Fin (D.C j) => D.G j k.succ * D.Q P j k) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hz])
    simp [H, SharedCircuits.U, circuitProd, hList]
  have hsplit : B + Q = ∑ j, (c j : ℂ) • Am j := by
    dsimp only [B, Q]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hAm']
    by_cases hz : D.C j = 0
    · simp [u, hz, hzero j hz]
    · simp [u, hz]
  have hQ : ‖Q‖ ≤ a := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum ?_) hmass)
    intro j _
    have hH : ‖H j‖ ≤ 1 := norm_signal_block_le_one _ sig0 (hAm j).1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hu j)]
    simpa using mul_le_mul_of_nonneg_left hH (hu j)
  have hB : ‖B‖ ≤ a + a := by
    have hBeq : B = (∑ j, (c j : ℂ) • Am j) - Q := eq_sub_of_add_eq hsplit
    rw [hBeq]
    exact (norm_sub_le _ _).trans (add_le_add hA hQ)
  have hBscaled : ‖(t : ℂ) • B‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    calc
      _ ≤ t * (a + a) := mul_le_mul_of_nonneg_left hB ht
      _ ≤ 1 / 2 := by nlinarith only [hta]
  have hF_eq : F = (t : ℂ) • B := if_pos hBscaled
  have hQscaled : (∑ j, (↑(t * u j) : ℂ) • H j) = (t : ℂ) • Q := by
    dsimp only [Q]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, Complex.ofReal_mul]
  have heq : F + ∑ j, (↑(t * u j) : ℂ) • H j =
      ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j := by
    rw [hF_eq, hQscaled, ← smul_add, hsplit]
    push_cast [t]
    rfl
  have h := hcirc P hP
  change circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
    (F + ∑ j, (↑(t * u j) : ℂ) • H j) at h
  rw [heq] at h
  exact h
