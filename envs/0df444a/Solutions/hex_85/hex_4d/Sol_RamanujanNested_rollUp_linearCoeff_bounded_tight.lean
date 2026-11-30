-- Prove2me | solution 1 for RamanujanNested.rollUp_linearCoeff_bounded_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:17:13.403278+00:00
-- url     : https://prove2.me/submissions/c482e80b-60cc-4116-ad61-8da4921c9276

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Theorems.hex_97.hex_27.Thm_RamanujanNested_tightShift_sq_eq
public import Theorems.hex_6a.hex_ad.Thm_RamanujanNested_tightShift_nonneg
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → m ≤ 1 → 2 * m ≤ N → 0 ≤ T → T ≤ N + tightShift m →
      0 ≤ rollUp (linearCoeff m N) T d ∧ rollUp (linearCoeff m N) T d ≤ N + tightShift m := by
  intro d
  induction d with
  | zero =>
    intro m N T _ _ _ hT0 hTN
    exact ⟨hT0, hTN⟩
  | succ n ih =>
    intro m N T hm hm1 hN hT0 hTN
    have hN1 : 2 * m ≤ N + m := by linarith
    have hTN1 : T ≤ (N + m) + tightShift m := by linarith
    obtain ⟨_, hhi⟩ := ih m (N + m) T hm hm1 hN1 hT0 hTN1
    have hshift : (fun k => linearCoeff m N (k + 1)) = linearCoeff m (N + m) := by
      funext k
      unfold linearCoeff
      push_cast
      ring
    have ha1 : linearCoeff m N 1 = N - m := by
      unfold linearCoeff
      push_cast
      ring
    have ha1_nonneg : 0 ≤ linearCoeff m N 1 := by
      rw [ha1]; linarith
    rw [rollUp_succ, hshift]
    have hs_eq := tightShift_sq_eq m
    have hs_nonneg := tightShift_nonneg hm1
    have hkey : (N + tightShift m) ^ 2 -
        (1 + (N - m) * ((N + m) + tightShift m)) = (tightShift m) * (N - 2 * m) := by
      linear_combination hs_eq
    have hprod_nonneg : 0 ≤ (tightShift m) * (N - 2 * m) :=
      mul_nonneg hs_nonneg (by linarith)
    have hceil_ineq :
        1 + (N - m) * ((N + m) + tightShift m) ≤ (N + tightShift m) ^ 2 := by
      linarith [hkey, hprod_nonneg]
    have hradicand_le :
        1 + linearCoeff m N 1 * rollUp (linearCoeff m (N + m)) T n ≤ (N + tightShift m) ^ 2 := by
      rw [ha1]
      have hmul : (N - m) * rollUp (linearCoeff m (N + m)) T n ≤ (N - m) * ((N + m) + tightShift m) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      linarith [hmul, hceil_ineq]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc Real.sqrt (1 + linearCoeff m N 1 * rollUp (linearCoeff m (N + m)) T n)
        ≤ Real.sqrt ((N + tightShift m) ^ 2) := Real.sqrt_le_sqrt hradicand_le
      _ = N + tightShift m := Real.sqrt_sq (by linarith [hs_nonneg])
end RamanujanNested
