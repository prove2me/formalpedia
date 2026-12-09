-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_solovay_kitaev_words
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:07.733184+00:00
-- url     : https://prove2.me/submissions/7b889225-24e4-48df-954e-b6e6a5ec77cb

import Mathlib
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Theorems.hex_19.hex_e1.Thm_SKAlgorithm_Qudit_theorem_1

set_option autoImplicit false
set_option linter.all false

open Matrix QAlgorithms SKAlgorithm.Qudit
open scoped Matrix.Norms.L2Operator

private theorem universal_from_dense {d : ℕ} (G : Finset (SU d))
    (hInv : ∀ g ∈ G, g⁻¹ ∈ G) (hD : Dense ((Subgroup.closure (G:Set (SU d))):Set (SU d))) :
    IsInstructionSet G := by
  classical
  have Hword (x : SU d) (hx : x ∈ Subgroup.closure (G:Set (SU d))) :
      ∃ S : List (SU d), (∀ g ∈ S, g ∈ G) ∧ S.prod=x := by
    induction hx using Subgroup.closure_induction with
    | mem g hg => exact ⟨[g],by simpa using hg,by simp⟩
    | one => exact ⟨[],by simp,by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨S,hS,rfl⟩ := hx
      obtain ⟨T,hT,rfl⟩ := hy
      exact ⟨S++T,fun g hg => (List.mem_append.mp hg).elim (hS g) (hT g),List.prod_append⟩
    | inv x _ hx =>
      obtain ⟨S,hS,rfl⟩ := hx
      refine ⟨(S.map Inv.inv).reverse,?_,(List.prod_inv_reverse S).symm⟩
      intro g hg
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      exact hInv h (hS h hh)
  refine ⟨hInv,?_⟩
  intro U ε hε
  let f (V : SU d) := opDist U V
  have fcont : Continuous f := by
    change Continuous (fun V : SU d => ‖U.val-V.val‖)
    exact (continuous_const.sub continuous_subtype_val).norm
  have hOpen : IsOpen {V | f V < ε} := isOpen_lt fcont continuous_const
  have hU : U ∈ {V | f V < ε} := by simpa [f,opDist,specNorm] using hε
  obtain ⟨V,hClose,hV⟩ := (mem_closure_iff_nhds.mp (hD U)) _ (hOpen.mem_nhds hU)
  obtain ⟨S,hS,rfl⟩ := Hword V hV
  exact ⟨S,hS,hClose⟩

theorem solution {d : ℕ} (G : Finset (SU d))
    (hInv : ∀ g ∈ G, g⁻¹ ∈ G) (hD : Dense ((Subgroup.closure (G:Set (SU d))):Set (SU d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ L : ℕ, (L:ℝ) ≤ C*((k:ℝ)+1)^4 ∧
      ∀ U : SU d, ∃ S : List (SU d), S.length ≤ L ∧ (∀ g ∈ S, g ∈ G) ∧
        ‖U.val-(S.prod).val‖ < 1/(4*((k:ℝ)+1)) := by
  obtain ⟨C,hC,sk⟩ := SKAlgorithm.Qudit.theorem_1 d G (universal_from_dense G hInv hD)
  refine ⟨C*6^4+1,by positivity,?_⟩
  intro k
  let x := (k:ℝ)+1
  let ε := 1/(4*x)
  let L := ⌈C*(6*x)^4⌉₊
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hCpos : 0 ≤ C*(6*x)^4 := by positivity
  refine ⟨L,?_,?_⟩
  · have H := Nat.ceil_lt_add_one hCpos
    have H₁ : 1 ≤ x^4 := one_le_pow₀ hx
    calc
      (L:ℝ) ≤ C*(6*x)^4+1 := H.le
      _ ≤ (C*6^4+1)*x^4 := by rw [mul_pow]; nlinarith
  · intro U
    obtain ⟨S,hS,hLen,hE⟩ := sk ε hε U
    have hlog : Real.log (2+1/ε) ≤ 6*x := by
      have E : 2+1/ε = 2+4*x := by simp [ε]
      rw [E]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2+4*x by linarith)]
    have hy : 1 ≤ 2+1/ε := by linarith [one_div_nonneg.mpr hε.le]
    have hlog₀ : 0 ≤ Real.log (2+1/ε) := Real.log_nonneg hy
    have hRatio : Real.log 5/Real.log (3/2) ≤ 4 := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
      have H := Real.log_le_log (by norm_num : (0:ℝ)<5) (show (5:ℝ)≤((3:ℝ)/2)^4 by norm_num)
      rw [Real.log_pow] at H
      exact H
    have hRnon : 0 ≤ Real.log 5/Real.log (3/2) := by
      exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have hPow : Real.log (2+1/ε)^(Real.log 5/Real.log (3/2)) ≤ (6*x)^4 := by
      calc
        _ ≤ (6*x)^(Real.log 5/Real.log (3/2)) := Real.rpow_le_rpow hlog₀ hlog hRnon
        _ ≤ (6*x)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hRatio
        _ = _ := by norm_cast
    refine ⟨S,?_,hS,hE⟩
    have H : (S.length:ℝ) ≤ L := hLen.trans
      ((mul_le_mul_of_nonneg_left hPow hC.le).trans (Nat.le_ceil _))
    exact_mod_cast H
