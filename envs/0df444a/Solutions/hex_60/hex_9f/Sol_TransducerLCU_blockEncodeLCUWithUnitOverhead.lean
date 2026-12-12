-- Prove2me | solution 1 for TransducerLCU.blockEncodeLCUWithUnitOverhead
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:39:15.357342+00:00
-- url     : https://prove2.me/submissions/26eee619-2671-4f44-8dc2-aad46a115dce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Theorems.hex_9b.hex_52.Thm_TransducerLCU_blockEncodeLCUPublicOffset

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

set_option maxHeartbeats 600000 in
theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a ε : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j → 0 < ε →
        0 < (∑ j, c j * α j * D.C j) →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ K * (D.Cmax * ell (1 / ε) +
            (1 + (∑ j, c j * α j * D.C j) / a) * ell (1 / ε) ^ 2) ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j‖ ≤ K * ε := by
  obtain ⟨K, hK, construct⟩ := blockEncodeLCUPublicOffset
  refine ⟨3 * K, by positivity, ?_⟩
  classical
  intro Sys Sig Ix _ _ _ _ _ _ sig0 r D c α a ε hc hα ha _ hε hcost
  let w : Ix → ℝ := fun j => c j * α j
  let u : Ix → ℝ := fun j => if D.C j = 0 then 0 else w j
  let W : ℝ := ∑ j, w j * D.C j
  let L : ℝ := ell (1 / ε)
  let B : Matrix Sys Sys ℂ :=
    ∑ j, if D.C j = 0 then (w j : ℂ) • blockOf (D.G j 0) sig0 else 0
  let b : ℝ := a + ∑ j, u j
  let F : Matrix Sys Sys ℂ := if Bᴴ = B ∧ ‖B‖ ≤ b then B else 0
  have hw (j : Ix) : 0 ≤ w j := mul_nonneg (hc j).le (hα j).le
  have hu (j : Ix) : 0 ≤ u j := by
    by_cases hz : D.C j = 0 <;> simp [u, hz, hw]
  have hmass : ∑ j, u j ≤ W := by
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hz : D.C j = 0
    · simp [u, hz]
    · have hC : (1 : ℝ) ≤ D.C j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      simpa [u, hz] using mul_le_mul_of_nonneg_left hC (hw j)
  have hweighted : ∑ j, u j * D.C j = W := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : D.C j = 0 <;> simp [u, hz]
  have hCmax : 1 ≤ D.Cmax := by
    by_contra! h
    have hz (j : Ix) : D.C j = 0 := by
      have hh : D.C j ≤ D.Cmax := Finset.le_sup (f := D.C) (Finset.mem_univ j)
      omega
    have hh : W = 0 := by simp [W, hz]
    exact (ne_of_gt hcost) hh
  have humass : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun j _ => hu j
  have hb : 0 ≤ b := add_nonneg ha.le humass
  have hR : a ≤ b + ∑ j, u j := by
    dsimp only [b]
    linarith
  have hF : Fᴴ = F ∧ ‖F‖ ≤ b := by
    dsimp only [F]
    split_ifs with h
    · exact h
    · simp [hb]
  obtain ⟨circ, hq, hcirc⟩ :=
    construct Sys Sig Ix sig0 r D F u b a ε hF.1 hF.2 hu hCmax ha hR hε
  refine ⟨circ, ?_, ?_⟩
  · have hterms : b + (∑ j, u j) + ∑ j, u j * D.C j ≤ a + 3 * W := by
      rw [hweighted]
      dsimp only [b]
      linarith
    have hL : 1 ≤ L := le_max_left _ _
    have hmax : 0 ≤ (D.Cmax : ℝ) * L := mul_nonneg (by positivity) (by linarith)
    have hscaled :
        (b + (∑ j, u j) + ∑ j, u j * D.C j) / a ≤ 3 * (1 + W / a) := by
      calc
        _ ≤ (a + 3 * W) / a := div_le_div_of_nonneg_right hterms ha.le
        _ = 1 + 3 * (W / a) := by field_simp [ha.ne']
        _ ≤ _ := by linarith
    have hcompare :
        (D.Cmax : ℝ) * L + (b + (∑ j, u j) + ∑ j, u j * D.C j) / a * L ^ 2 ≤
          3 * ((D.Cmax : ℝ) * L + (1 + W / a) * L ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hscaled (sq_nonneg L)
      linarith
    calc
      (circ.queryCount : ℝ) ≤ K * ((D.Cmax : ℝ) * L +
          (b + (∑ j, u j) + ∑ j, u j * D.C j) / a * L ^ 2) := hq
      _ ≤ K * (3 * ((D.Cmax : ℝ) * L + (1 + W / a) * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hcompare hK.le
      _ = 3 * K * ((D.Cmax : ℝ) * L + (1 + W / a) * L ^ 2) := by ring
  · intro P Am hP hAm hA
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
    have hQ : ‖Q‖ ≤ ∑ j, u j := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro j _
      have hH : ‖H j‖ ≤ 1 := norm_signal_block_le_one _ sig0 (hAm j).1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hu j)]
      simpa using mul_le_mul_of_nonneg_left hH (hu j)
    have hB : ‖B‖ ≤ b := by
      have hBeq : B = (∑ j, (c j : ℂ) • Am j) - Q := eq_sub_of_add_eq hsplit
      rw [hBeq]
      exact (norm_sub_le _ _).trans (add_le_add hA hQ)
    have hHermBlock (j : Ix) : (H j)ᴴ = H j := by
      change (blockOf (D.U P j) sig0)ᴴ = blockOf (D.U P j) sig0
      ext i k
      have h := congrFun (congrFun (hAm j).2.1 (sig0, i)) (sig0, k)
      exact h
    have hHerm : Bᴴ = B := by
      dsimp only [B]
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : D.C j = 0
      · simp [hz, ← hzero j hz, Matrix.conjTranspose_smul, hHermBlock]
      · simp [hz]
    have hF_eq : F = B := if_pos ⟨hHerm, hB⟩
    have hsum : F + Q = ∑ j, (c j : ℂ) • Am j := by rw [hF_eq, hsplit]
    have hProm (j : Ix) : IsHermitianBlockEncoding (D.U P j) sig0 (H j) :=
      ⟨(hAm j).1, (hAm j).2.1, rfl⟩
    have hnorm : ‖F + Q‖ ≤ a :=
      (congrArg (fun M : Matrix Sys Sys ℂ => ‖M‖) hsum).le.trans hA
    obtain ⟨A', hblock, herr⟩ := hcirc P hP hProm hnorm
    refine ⟨A', hblock, ?_⟩
    change ‖A' - ((16 * a)⁻¹ : ℂ) • (F + Q)‖ ≤ K * ε at herr
    have heq : ‖A' - ((16 * a)⁻¹ : ℂ) • (F + Q)‖ =
        ‖A' - ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j‖ :=
      congrArg (fun M : Matrix Sys Sys ℂ => ‖A' - ((16 * a)⁻¹ : ℂ) • M‖) hsum
    have herror := heq.symm.le.trans herr
    exact herror.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)
