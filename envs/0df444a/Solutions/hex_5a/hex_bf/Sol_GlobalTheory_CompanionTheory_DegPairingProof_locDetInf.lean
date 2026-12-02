-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.locDetInf
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:24:01.753685+00:00
-- url     : https://prove2.me/submissions/8c6ca817-11f3-4dd2-817b-12d40d6ac551

import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (hM : MulI) {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : g.det ≠ 0) :
    Real.log (‖g.det‖ ^ 2) ≤ n * (Real.posLog ((n : ℝ) * n) + Real.posLog (sz g ^ 2))  := by
  classical
  have hbdd : BddAbove (Set.range fun p : Fin n × Fin n => ‖g p.1 p.2‖) := (Set.finite_range _).bddAbove
  have hsz : ∀ i j, ‖g i j‖ ≤ sz g := fun i j => le_ciSup hbdd (i, j)
  have hnn : 0 ≤ sz g := Real.iSup_nonneg (fun _ => norm_nonneg _)
  have hterm : ∀ σ : Equiv.Perm (Fin n), ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, g (σ i) i‖ ≤ (sz g) ^ n := by
    intro σ
    have hε : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = (1 : ℝ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hε, one_mul, norm_prod]
    calc ∏ i, ‖g (σ i) i‖ ≤ ∏ _i : Fin n, sz g :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hsz _ _)
      _ = (sz g) ^ n := by simp
  have hbound : ‖g.det‖ ≤ (n : ℝ) ^ n * (sz g) ^ n := by
    rw [Matrix.det_apply']
    calc ‖∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, g (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, g (σ i) i‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (sz g) ^ n := Finset.sum_le_sum (fun σ _ => hterm σ)
      _ = (n.factorial : ℝ) * (sz g) ^ n := by simp [Finset.sum_const, Fintype.card_perm]
      _ ≤ (n : ℝ) ^ n * (sz g) ^ n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hnn n)
          exact_mod_cast Nat.factorial_le_pow n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hdetpos : 0 < ‖g.det‖ := norm_pos_iff.2 hg
    have hszpos : 0 < sz g := by
      by_contra hle
      have h0 : sz g = 0 := le_antisymm (not_lt.1 hle) hnn
      rw [h0, zero_pow hpos.ne', mul_zero] at hbound
      exact absurd hbound (not_le.2 hdetpos)
    have hnpos : (0 : ℝ) < (n : ℝ) * n := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 hpos
      positivity
    have key : ‖g.det‖ ^ 2 ≤ ((n : ℝ) * n) ^ n * ((sz g) ^ 2) ^ n := by
      calc ‖g.det‖ ^ 2 ≤ ((n : ℝ) ^ n * (sz g) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ((n : ℝ) * n) ^ n * ((sz g) ^ 2) ^ n := by ring
    have hlog : Real.log (‖g.det‖ ^ 2) ≤ n * Real.log ((n : ℝ) * n) + n * Real.log ((sz g) ^ 2) := by
      calc Real.log (‖g.det‖ ^ 2) ≤ Real.log (((n : ℝ) * n) ^ n * ((sz g) ^ 2) ^ n) :=
            Real.log_le_log (pow_pos hdetpos 2) key
        _ = n * Real.log ((n : ℝ) * n) + n * Real.log ((sz g) ^ 2) := by
            rw [Real.log_mul (pow_pos hnpos n).ne' (pow_pos (pow_pos hszpos 2) n).ne', Real.log_pow, Real.log_pow]
    calc Real.log (‖g.det‖ ^ 2) ≤ n * Real.log ((n : ℝ) * n) + n * Real.log ((sz g) ^ 2) := hlog
      _ ≤ n * Real.posLog ((n : ℝ) * n) + n * Real.posLog ((sz g) ^ 2) := by
          have h1 : Real.log ((n : ℝ) * n) ≤ Real.posLog ((n : ℝ) * n) := by simp [Real.posLog]
          have h2 : Real.log ((sz g) ^ 2) ≤ Real.posLog ((sz g) ^ 2) := by simp [Real.posLog]
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
      _ = n * (Real.posLog ((n : ℝ) * n) + Real.posLog ((sz g) ^ 2)) := by ring

