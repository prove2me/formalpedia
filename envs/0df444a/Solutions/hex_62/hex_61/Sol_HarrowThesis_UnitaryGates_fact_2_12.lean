-- Prove2me | solution 1 for HarrowThesis.UnitaryGates.fact_2_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:56:42.664572+00:00
-- url     : https://prove2.me/submissions/171022f1-77af-4ba7-8389-dd393e4b5b1a

import Mathlib
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open HarrowThesis.UnitaryGates

namespace F212

variable {X : Type} [Fintype X] [DecidableEq X]

lemma diag_sandwich (Q : Matrix X X ℂ) (ν : X → ℝ) (i : X) :
    (Q * Matrix.diagonal (fun j => (ν j : ℂ)) * Qᴴ) i i
      = ∑ j, (Complex.normSq (Q i j) : ℂ) * ν j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_assoc,
    mul_comm (ν j : ℂ), ← mul_assoc, Complex.mul_conj]

lemma row_sum {Q : Matrix X X ℂ} (hQ : Q ∈ Matrix.unitaryGroup X ℂ) (i : X) :
    ∑ j, Complex.normSq (Q i j) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hQ
  have h2 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.star_apply, Matrix.one_apply_eq] at h2
  have : (∑ j, (Complex.normSq (Q i j) : ℂ)) = 1 := by
    rw [← h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma col_sum {Q : Matrix X X ℂ} (hQ : Q ∈ Matrix.unitaryGroup X ℂ) (j : X) :
    ∑ i, Complex.normSq (Q i j) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hQ
  have h2 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.star_apply, Matrix.one_apply_eq] at h2
  have : (∑ i, (Complex.normSq (Q i j) : ℂ)) = 1 := by
    rw [← h2]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  exact_mod_cast this

lemma ds_ineq (S : X → X → ℝ) (ν μ : X → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hr : ∀ i, ∑ j, S i j = 1)
    (hc : ∀ j, ∑ i, S i j = 1) (hν : ∀ j, 0 ≤ ν j) (hμ : ∀ i, μ i = ∑ j, S i j * ν j) :
    ∑ j, Real.negMulLog (ν j) ≤ ∑ i, Real.negMulLog (μ i) := by
  have h1 : ∀ i, ∑ j, S i j * Real.negMulLog (ν j) ≤ Real.negMulLog (μ i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := S i) (p := ν)
      (fun j _ => hS i j) (hr i) (fun j _ => hν j)
    simp only [smul_eq_mul] at this
    rw [hμ i]; exact this
  calc ∑ j, Real.negMulLog (ν j) = ∑ j, (∑ i, S i j) * Real.negMulLog (ν j) := by simp [hc]
    _ = ∑ i, ∑ j, S i j * Real.negMulLog (ν j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i

lemma jensen_part (q μ : X → ℝ) (K P' : ℝ) (hq : ∀ i, 0 ≤ q i) (hμ : ∀ i, 0 ≤ μ i)
    (hK : ∑ i, q i = K) (hP : ∑ i, q i * μ i = P') :
    ∑ i, q i * Real.negMulLog (μ i) ≤ K * Real.negMulLog (P' / K) := by
  rcases eq_or_lt_of_le (show 0 ≤ K from hK ▸ Finset.sum_nonneg fun i _ => hq i) with h0 | hpos
  · have hz : ∀ i, q i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq i).mp (hK.trans h0.symm) i (Finset.mem_univ _)
    simp [hz, ← h0]
  · have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun i => q i / K) (p := μ)
      (fun i _ => div_nonneg (hq i) hpos.le) (by rw [← Finset.sum_div, hK, div_self hpos.ne'])
      (fun i _ => hμ i)
    simp only [smul_eq_mul] at this
    have e1 : ∑ i, q i / K * μ i = P' / K := by
      rw [← hP, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1] at this
    have e2 : ∑ i, q i / K * Real.negMulLog (μ i) = (∑ i, q i * Real.negMulLog (μ i)) / K := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2, div_le_iff₀ hpos] at this
    linarith

lemma proj_diag (P W : Matrix X X ℂ) (hPh : P.IsHermitian) (hPP : P * P = P) (i : X) :
    ∃ r : ℝ, 0 ≤ r ∧ (star W * P * W) i i = (r : ℂ) := by
  refine ⟨∑ x, Complex.normSq ((P * W) x i), Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  have e : star W * P * W = (P * W)ᴴ * (P * W) := by
    rw [Matrix.conjTranspose_mul, hPh.eq, Matrix.star_eq_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P P W, hPP]
  rw [e, Matrix.mul_apply]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj]

lemma spec (A : Matrix X X ℂ) (hA : A.IsHermitian) :
    ∃ W : Matrix X X ℂ, W ∈ Matrix.unitaryGroup X ℂ ∧
      A = W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * star W := by
  refine ⟨_, hA.eigenvectorUnitary.2, ?_⟩
  have := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma part2 (k D p : ℝ) (hk : 1 ≤ k) (hD : 0 ≤ D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hD0 : D = 0 → p = 1) :
    -(k * (p / k) * Real.logb 2 (p / k)) - D * ((1 - p) / D) * Real.logb 2 ((1 - p) / D)
      = binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 D := by
  have hk0 : k ≠ 0 := by linarith
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold binEntropy
  simp only [Real.logb, Real.negMulLog]
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h
    have hDne : D ≠ 0 := fun h => by have := hD0 h; norm_num at this
    simp only [zero_div, mul_zero, zero_mul, sub_zero, Real.log_one, neg_zero, zero_add,
      Real.log_zero, one_div, Real.log_inv, add_zero, one_mul]
    field_simp
    ring
  · rcases eq_or_lt_of_le hp1 with h1 | h1
    · subst h1
      simp only [sub_self, zero_div, mul_zero, zero_mul, sub_zero, Real.log_one, neg_zero,
        zero_add, Real.log_zero, one_div, Real.log_inv, add_zero, one_mul, mul_one]
      field_simp
    · have hDne : D ≠ 0 := fun h => by have := hD0 h; linarith
      have h1p : 1 - p ≠ 0 := by linarith
      rw [Real.log_div h.ne' hk0, Real.log_div h1p hDne]
      field_simp
      ring

lemma part3 (k d p : ℝ) (hk : 1 ≤ k) (hD : 0 ≤ d - k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hD0 : d - k = 0 → p = 1) :
    binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 (d - k)
      < 1 + Real.logb 2 k + (1 - p) * Real.logb 2 d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbe : binEntropy p = Real.binEntropy p / Real.log 2 := by
    unfold binEntropy; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hA : binEntropy p ≤ 1 := by
    rw [hbe, div_le_one hl2]; exact Real.binEntropy_le_log_two
  have hA' : p ≠ 2⁻¹ → binEntropy p < 1 := by
    intro hne
    rw [hbe, div_lt_one hl2]; exact Real.binEntropy_lt_log_two.mpr hne
  have hk' : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two hk
  have hB : p * Real.logb 2 k ≤ Real.logb 2 k := by nlinarith
  have hC : Real.logb 2 (d - k) ≤ Real.logb 2 d := by
    rcases eq_or_lt_of_le hD with h | h
    · rw [← h, Real.logb_zero]; exact Real.logb_nonneg one_lt_two (by linarith)
    · exact Real.logb_le_logb_of_le one_lt_two h (by linarith)
  by_cases hp : p = 2⁻¹
  · have hDpos : 0 < d - k := by
      rcases eq_or_lt_of_le hD with h | h
      · have := hD0 h.symm; rw [hp] at this; norm_num at this
      · exact h
    have hlt : Real.logb 2 (d - k) < Real.logb 2 d :=
      Real.logb_lt_logb one_lt_two hDpos (by linarith)
    have : (1 - p) * Real.logb 2 (d - k) < (1 - p) * Real.logb 2 d :=
      mul_lt_mul_of_pos_left hlt (by rw [hp]; norm_num)
    linarith
  · have : (1 - p) * Real.logb 2 (d - k) ≤ (1 - p) * Real.logb 2 d :=
      mul_le_mul_of_nonneg_left hC (by linarith)
    have := hA' hp
    linarith

end F212

open F212 in
theorem solution {X : Type} [Fintype X] [DecidableEq X] (ρ P : Matrix X X ℂ) (k : ℕ) (p : ℝ)
    (hρ : HarrowThesis.Resources.IsDensity ρ) (hPh : P.IsHermitian) (hPP : P * P = P) (hk : P.trace = (k : ℂ))
    (hk1 : 1 ≤ k) (hp : (P * ρ).trace = (p : ℂ)) :
    vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ≤
      -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) ∧
    -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) =
      binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) ∧
    binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) <
      1 + Real.logb 2 k + (1 - p) * Real.logb 2 (Fintype.card X) ∧
    vnEntropy ρ ≤ vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ∧
    vnEntropy ρ ≤ (1 - p) * Real.logb 2 (Fintype.card X) + 1 + Real.logb 2 k := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hρh := hpsd.isHermitian
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = P * ρ * P + (1 - P) * ρ * (1 - P) := ⟨_, rfl⟩
  rw [← hσdef]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hQh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hPP]
  have hPQ : P * (1 - P) = 0 := by simp [Matrix.mul_sub, hPP]
  have hσpsd : σ.PosSemidef := by
    have h1 := hpsd.conjTranspose_mul_mul_same P
    have h2 := hpsd.conjTranspose_mul_mul_same (1 - P)
    rw [hPh.eq] at h1; rw [hQh.eq] at h2
    rw [hσdef]; exact h1.add h2
  have hσh := hσpsd.isHermitian
  obtain ⟨W, hWmem, hspecσ⟩ := spec σ hσh
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hσh.eigenvalues := ⟨_, rfl⟩
  rw [← hμdef] at hspecσ
  have hμnn : ∀ i, 0 ≤ μ i := by rw [hμdef]; exact hσpsd.eigenvalues_nonneg
  have hWW : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWmem
  have hWW' : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hWmem
  have hdiag : Matrix.diagonal (fun j => (μ j : ℂ)) = star W * σ * W := by
    conv_rhs => rw [hspecσ]
    simp only [Matrix.mul_assoc]
    rw [hWW, ← Matrix.mul_assoc (star W), hWW]; simp
  have hHσ : vnEntropy σ = (∑ i, Real.negMulLog (μ i)) / Real.log 2 := by
    unfold vnEntropy shannon; rw [dif_pos hσh, Finset.sum_div, hμdef]
  -- the weights q
  choose q hq0 hqe using proj_diag P W hPh hPP
  choose q' hq'0 hq'e using proj_diag (1 - P) W hQh hQQ
  have hqq : ∀ i, q i + q' i = 1 := by
    intro i
    have : (star W * P * W) i i + (star W * (1 - P) * W) i i = 1 := by
      rw [← Matrix.add_apply, ← Matrix.add_mul, ← Matrix.mul_add]; simp [hWW]
    rw [hqe, hq'e] at this; exact_mod_cast this
  have hsumq : ∑ i, q i = k := by
    have : (∑ i, (q i : ℂ)) = k := by
      simp only [← hqe]
      rw [← hk]; show Matrix.trace (star W * P * W) = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
    exact_mod_cast this
  have htrPσ : (P * σ).trace = p := by
    have e : P * σ = P * ρ * P := by
      rw [hσdef]
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, hPP, hPQ, Matrix.zero_mul, add_zero]
    rw [e, Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hPP, hp]
  have hsumμq : ∑ i, q i * μ i = p := by
    have : (∑ i, (q i : ℂ) * μ i) = p := by
      rw [← htrPσ]
      have e : P * σ = P * W * Matrix.diagonal (fun j => (μ j : ℂ)) * star W := by
        conv_lhs => rw [hspecσ]
        simp only [Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, hqe]
    exact_mod_cast this
  have hsumμ : ∑ i, μ i = 1 := by
    have h1 := hσh.trace_eq_sum_eigenvalues
    have h2 : σ.trace = 1 := by
      rw [hσdef, Matrix.trace_add, Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc P P ρ, hPP,
        Matrix.trace_mul_comm ((1 - P) * ρ) (1 - P), ← Matrix.mul_assoc (1 - P) (1 - P) ρ, hQQ,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, htr]
      ring
    rw [h2, ← hμdef] at h1
    have h3 : ((∑ i, μ i : ℝ) : ℂ) = 1 := by
      rw [h1]; push_cast; rfl
    exact_mod_cast h3
  have hq'eq : ∀ i, q' i = 1 - q i := fun i => by linarith [hqq i]
  have hsumq' : ∑ i, q' i = (Fintype.card X : ℝ) - k := by
    simp only [hq'eq, Finset.sum_sub_distrib, hsumq]; simp
  have hsumμq' : ∑ i, q' i * μ i = 1 - p := by
    simp only [hq'eq, sub_mul, one_mul, Finset.sum_sub_distrib, hsumq, hsumμ, hsumμq]
  have hp0 : 0 ≤ p := hsumμq ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (hμnn i)
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 1 - p := hsumμq' ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hq'0 i) (hμnn i)
    linarith
  have hD : 0 ≤ (Fintype.card X : ℝ) - k := hsumq' ▸ Finset.sum_nonneg fun i _ => hq'0 i
  have hD0 : (Fintype.card X : ℝ) - k = 0 → p = 1 := by
    intro h0
    have hz : ∀ i, q' i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq'0 i).mp (hsumq'.trans h0) i (Finset.mem_univ _)
    have : (0:ℝ) = 1 - p := by rw [← hsumμq']; simp [hz]
    linarith
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  -- part 1
  have c1 : vnEntropy σ ≤
      -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) := by
    have j1 := jensen_part q μ k p hq0 hμnn hsumq hsumμq
    have j2 := jensen_part q' μ _ (1 - p) hq'0 hμnn hsumq' hsumμq'
    have hsplit : ∑ i, Real.negMulLog (μ i)
        = ∑ i, q i * Real.negMulLog (μ i) + ∑ i, q' i * Real.negMulLog (μ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul, hqq i, one_mul]
    have hE : -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k))
        = ((k : ℝ) * Real.negMulLog (p / k) + ((Fintype.card X : ℝ) - k) *
            Real.negMulLog ((1 - p) / ((Fintype.card X : ℝ) - k))) / Real.log 2 := by
      simp only [Real.logb, Real.negMulLog]; ring
    rw [hE, hHσ, hsplit]
    exact div_le_div_of_nonneg_right (add_le_add j1 j2) hl2.le
  have c2 := part2 k ((Fintype.card X : ℝ) - k) p hk1' hD hp0 hp1 hD0
  have c3 := part3 k (Fintype.card X : ℝ) p hk1' hD hp0 hp1 hD0
  -- part 4 : pinching
  have c4 : vnEntropy ρ ≤ vnEntropy σ := by
    obtain ⟨U, hUmem, hspecρ⟩ := spec ρ hρh
    obtain ⟨ν, hνdef⟩ : ∃ ν, ν = hρh.eigenvalues := ⟨_, rfl⟩
    rw [← hνdef] at hspecρ
    have hνnn : ∀ i, 0 ≤ ν i := by rw [hνdef]; exact hpsd.eigenvalues_nonneg
    have hHρ : vnEntropy ρ = (∑ i, Real.negMulLog (ν i)) / Real.log 2 := by
      unfold vnEntropy shannon; rw [dif_pos hρh, Finset.sum_div, hνdef]
    obtain ⟨V, hVdef⟩ : ∃ V, V = P + P - 1 := ⟨_, rfl⟩
    have hVV : V * V = 1 := by
      have : V * V = (P * P + P * P + (P * P + P * P)) - (P + P) - (P + P) + 1 := by
        rw [hVdef]; noncomm_ring
      rw [this, hPP]; abel
    have hVh : Vᴴ = V := by
      rw [hVdef]; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hPh.eq]
    have hVmem : V ∈ Matrix.unitaryGroup X ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hVh, hVV]
    have h2σ : σ + σ = ρ + V * ρ * V := by
      rw [hσdef, hVdef]; noncomm_ring
    have hWsmem : star W ∈ Matrix.unitaryGroup X ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_star]; exact hWW
    have hQ1 : star W * U ∈ Matrix.unitaryGroup X ℂ := mul_mem hWsmem hUmem
    have hQ2 : star W * V * U ∈ Matrix.unitaryGroup X ℂ := mul_mem (mul_mem hWsmem hVmem) hUmem
    have hkey : star W * (σ + σ) * W
        = (star W * U) * Matrix.diagonal (fun j => (ν j : ℂ)) * (star W * U)ᴴ
          + (star W * V * U) * Matrix.diagonal (fun j => (ν j : ℂ)) * (star W * V * U)ᴴ := by
      rw [h2σ]
      conv_lhs => rw [hspecρ]
      simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, hVh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hentry : ∀ i, μ i = ∑ j, ((Complex.normSq ((star W * U) i j)
        + Complex.normSq ((star W * V * U) i j)) / 2) * ν j := by
      intro i
      have h1 := congrFun (congrFun hkey i) i
      rw [Matrix.mul_add, Matrix.add_mul, ← hdiag, Matrix.add_apply, Matrix.add_apply,
        diag_sandwich, diag_sandwich, Matrix.diagonal_apply_eq] at h1
      have h2 : (μ i + μ i : ℝ) = ∑ j, Complex.normSq ((star W * U) i j) * ν j
          + ∑ j, Complex.normSq ((star W * V * U) i j) * ν j := by exact_mod_cast h1
      have h3 : ∑ j, ((Complex.normSq ((star W * U) i j)
          + Complex.normSq ((star W * V * U) i j)) / 2) * ν j
          = (∑ j, Complex.normSq ((star W * U) i j) * ν j
            + ∑ j, Complex.normSq ((star W * V * U) i j) * ν j) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h3, ← h2]; ring
    have hds := ds_ineq (fun i j => (Complex.normSq ((star W * U) i j)
        + Complex.normSq ((star W * V * U) i j)) / 2) ν μ
      (fun i j => div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))
      (fun i => by
        rw [← Finset.sum_div, Finset.sum_add_distrib, row_sum hQ1, row_sum hQ2]; norm_num)
      (fun j => by
        rw [← Finset.sum_div, Finset.sum_add_distrib, col_sum hQ1, col_sum hQ2]; norm_num)
      hνnn hentry
    rw [hHρ, hHσ]
    exact div_le_div_of_nonneg_right hds hl2.le
  refine ⟨c1, c2, c3, c4, ?_⟩
  have := c4.trans c1
  rw [c2] at this
  linarith
