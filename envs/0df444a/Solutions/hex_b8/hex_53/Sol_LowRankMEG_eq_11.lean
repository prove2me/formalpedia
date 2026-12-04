-- Prove2me | solution 1 for LowRankMEG.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:32:48.334346+00:00
-- url     : https://prove2.me/submissions/821e3e08-463d-4b7c-be48-b5dadecf714e

import Mathlib
import Definitions.hex_1d.hex_50.Def_LowRankMEG_Setting
import Definitions.hex_bf.hex_ad.Def_PSDPolyApprox_densityMatrices
import Definitions.hex_79.hex_b9.Def_LowRankMEG_bregman
import Definitions.hex_da.hex_34.Def_LowRankMEG_mlog
import Definitions.hex_0a.hex_e4.Def_LowRankMEG_megStep

open LowRankMEG

namespace LowRankMEGAux

theorem logY {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsSelfAdjoint M) (c : ℝ) (hc : 0 < c) :
    cfc Real.log (c • cfc Real.exp M) = M + Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hfin : (spectrum ℝ M).Finite := Matrix.finite_real_spectrum
  have h1 : c • cfc Real.exp M = cfc (fun x => c * Real.exp x) M :=
    (cfc_const_mul c Real.exp M (hfin.continuousOn _)).symm
  have hlog : ContinuousOn Real.log ((fun x => c * Real.exp x) '' spectrum ℝ M) :=
    (hfin.image _).continuousOn _
  rw [h1, ← cfc_comp Real.log (fun x => c * Real.exp x) M hM hlog (hfin.continuousOn _)]
  have h2 : (Real.log ∘ fun x => c * Real.exp x) = fun x => x + Real.log c := by
    funext x
    simp only [Function.comp]
    rw [Real.log_mul hc.ne' (Real.exp_pos x).ne', Real.log_exp]
    ring
  rw [h2, cfc_add (a := M) (f := fun x => x) (g := fun _ => Real.log c) (hf := hfin.continuousOn _) (hg := hfin.continuousOn _),
    cfc_id' ℝ M hM, cfc_const (Real.log c) M hM, Algebra.algebraMap_eq_smul_one]

theorem trace_exp_pos {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    0 < (cfc Real.exp M).trace := by
  rw [hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ => by simp [Real.exp_pos]) Finset.univ_nonempty

end LowRankMEGAux

theorem solution {n : ℕ} {f : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hS : Setting f grad β)
    {Xt X : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    (hXt : Xt ∈ PSDPolyApprox.densityMatrices n) (hXtpd : Xt.PosDef)
    (hX : X ∈ PSDPolyApprox.densityMatrices n) :
    let Z := megStep Xt (grad Xt) η
    η * (grad Xt * (Z - X)).trace ≤ ((mlog Xt - mlog Z) * (Z - X)).trace ∧
      ((mlog Xt - mlog Z) * (Z - X)).trace = bregman X Xt - bregman X Z - bregman Z Xt := by
  intro Z
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := hX.2
      simp [Matrix.trace] at this
    · exact h
  have hsym : Xt.IsSymm := by
    have := hXt.1.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hgs : IsSelfAdjoint (grad Xt) := by
    have := hS.symm Xt hsym
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hls : IsSelfAdjoint (mlog Xt) := cfc_predicate _ _
  have hM : IsSelfAdjoint (mlog Xt - η • grad Xt) := hls.sub ((IsSelfAdjoint.all η).smul hgs)
  have hb : 0 < (mexp (mlog Xt - η • grad Xt)).trace := LowRankMEGAux.trace_exp_pos hn _ hM
  have hZ : mlog Z = (mlog Xt - η • grad Xt) +
      Real.log ((mexp (mlog Xt - η • grad Xt)).trace)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    LowRankMEGAux.logY _ hM _ (inv_pos.mpr hb)
  have htZ : Z.trace = 1 := by
    show ((mexp (mlog Xt - η • grad Xt)).trace⁻¹ • mexp (mlog Xt - η • grad Xt)).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hb.ne']
  constructor
  · apply le_of_eq
    rw [hZ]
    have : mlog Xt - (mlog Xt - η • grad Xt +
        Real.log ((mexp (mlog Xt - η • grad Xt)).trace)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        η • grad Xt - Real.log ((mexp (mlog Xt - η • grad Xt)).trace)⁻¹ •
          (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
    rw [this, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul,
      Matrix.trace_smul, one_mul, Matrix.trace_sub, htZ, hX.2]
    simp
  · unfold bregman
    simp only [sub_mul, mul_sub, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (mlog Xt) Z, Matrix.trace_mul_comm (mlog Xt) X,
      Matrix.trace_mul_comm (mlog Z) Z, Matrix.trace_mul_comm (mlog Z) X]
    ring
