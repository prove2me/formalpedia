-- Prove2me | solution 1 for MatDiffQ.eq_B12_B27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:32:44.862596+00:00
-- url     : https://prove2.me/submissions/f154affe-f787-440d-9218-0192b8f761fb

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ
open Set

section aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def entryL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma entry_cont {f : ℝ → Matrix ι ι ℂ} {S : Set ℝ} (hf : ContinuousOn f S) (i j : ι) :
    ContinuousOn (fun s => f s i j) S :=
  (entryL i j).continuous.comp_continuousOn hf

private lemma mat_of_entries {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t) :
    HasDerivWithinAt Y Y' s t := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hY' : Y' = ∑ i, ∑ j, (Y' i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y']
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY, hY']
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).smul_const _

private lemma matcont_of_entries {Y : ℝ → Matrix ι ι ℂ} {S : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun u => Y u i j) S) : ContinuousOn Y S := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY]
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact (h i j).smul continuousOn_const

private lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma vnorm_eq (y : ι → ℂ) : vnorm y = ‖(EuclideanSpace.equiv ι ℂ).symm y‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  rfl

private lemma vnorm_mulVec_le (P : Matrix ι ι ℂ) (y : ι → ℂ) : vnorm (P *ᵥ y) ≤ ‖P‖ * vnorm y := by
  rw [vnorm_eq, vnorm_eq]
  exact Matrix.l2_opNorm_mulVec P ((EuclideanSpace.equiv ι ℂ).symm y)

end aux

section trans

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℝ → Matrix ι ι ℂ) (T K : ℝ)
  (W : ℝ → ℝ → Matrix ι ι ℂ)

private lemma tderiv (hW : IsTransition A T W) {s u : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => W v s) (W u s * A u) (Icc 0 T) u :=
  mat_of_entries ((hW s hs).2 u hu)

private lemma uniq_rmul (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (F G : ℝ → Matrix ι ι ℂ)
    (hF : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (F u * A u) (Icc 0 T) u)
    (hG : ∀ u ∈ Icc 0 T, HasDerivWithinAt G (G u * A u) (Icc 0 T) u)
    (r : ℝ) (hr : r ∈ Icc 0 T) (hFG : F r = G r) : ∀ t ∈ Icc 0 T, F t = G t := by
  have hlip : ∀ u ∈ Icc 0 T,
      LipschitzOnWith (Real.toNNReal K) (fun Z : Matrix ι ι ℂ => Z * A u) univ := by
    intro u hu
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul]
    calc ‖(x - y) * A u‖ ≤ ‖x - y‖ * ‖A u‖ := norm_mul_le _ _
      _ ≤ ‖x - y‖ * K := mul_le_mul_of_nonneg_left (hK u hu) (norm_nonneg _)
      _ ≤ (Real.toNNReal K : ℝ) * ‖x - y‖ := by
          rw [mul_comm]; gcongr; exact Real.le_coe_toNNReal K
  have hFc : ContinuousOn F (Icc 0 T) := fun u hu => (hF u hu).continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 T) := fun u hu => (hG u hu).continuousWithinAt
  intro t ht
  rcases le_total r t with hrt | htr
  · have := ODE_solution_unique_of_mem_Icc_right (v := fun u Z => Z * A u) (s := fun _ => univ)
      (K := Real.toNNReal K) (f := F) (g := G) (a := r) (b := T)
      (fun u hu => hlip u ⟨hr.1.trans hu.1, hu.2.le⟩)
      (hFc.mono (Icc_subset_Icc hr.1 le_rfl))
      (fun u hu => (hF u ⟨hr.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc (hr.1.trans hu.1) le_rfl)))
      (fun _ _ => mem_univ _)
      (hGc.mono (Icc_subset_Icc hr.1 le_rfl))
      (fun u hu => (hG u ⟨hr.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc (hr.1.trans hu.1) le_rfl)))
      (fun _ _ => mem_univ _) hFG
    exact this ⟨hrt, ht.2⟩
  · have := ODE_solution_unique_of_mem_Icc_left (v := fun u Z => Z * A u) (s := fun _ => univ)
      (K := Real.toNNReal K) (f := F) (g := G) (a := 0) (b := r)
      (fun u hu => hlip u ⟨hu.1.le, hu.2.trans hr.2⟩)
      (hFc.mono (Icc_subset_Icc le_rfl hr.2))
      (fun u hu => (hF u ⟨hu.1.le, hu.2.trans hr.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl (hu.2.trans hr.2))))
      (fun _ _ => mem_univ _)
      (hGc.mono (Icc_subset_Icc le_rfl hr.2))
      (fun u hu => (hG u ⟨hu.1.le, hu.2.trans hr.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl (hu.2.trans hr.2))))
      (fun _ _ => mem_univ _) hFG
    exact this ⟨ht.1, htr⟩

private lemma tcomp (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) : ∀ t ∈ Icc 0 T, W t s = W r s * W t r := by
  apply uniq_rmul A T K hK (fun t => W t s) (fun t => W r s * W t r)
  · intro u hu; exact tderiv A T W hW hs hu
  · intro u hu
    have := (tderiv A T W hW hr hu).const_mul (W r s)
    rw [← Matrix.mul_assoc] at this
    exact this
  · exact hr
  · simp [(hW r hr).1]

private lemma tinv (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) : W r s * W s r = 1 := by
  have := tcomp A T K W hW hK hr hs s hs
  rw [(hW s hs).1] at this
  exact this.symm

/-- backward Grönwall: `‖W(s, r)‖ ≤ e^{K(r - s)}` for `0 ≤ s ≤ r ≤ T`. -/
private lemma tback (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (hK0 : 0 ≤ K)
    {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (hrT : r ≤ T) :
    ‖W s r‖ ≤ Real.exp (K * (r - s)) := by
  have hr : r ∈ Icc 0 T := ⟨hs0.trans hsr, hrT⟩
  set f : ℝ → Matrix ι ι ℂ := fun v => W (r - v) r with hf
  have hmaps : MapsTo (fun v : ℝ => r - v) (Icc 0 (r - s)) (Icc 0 T) := by
    intro v hv; exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hfd : ∀ v ∈ Icc 0 (r - s), HasDerivWithinAt f
      ((-1 : ℝ) • (W (r - v) r * A (r - v))) (Icc 0 (r - s)) v := by
    intro v hv
    have h1 := tderiv A T W hW hr (hmaps hv)
    have h2 : HasDerivWithinAt (fun v : ℝ => r - v) (-1) (Icc 0 (r - s)) v :=
      ((hasDerivAt_id v).const_sub r).hasDerivWithinAt
    exact h1.scomp v h2 hmaps
  have hfc : ContinuousOn f (Icc 0 (r - s)) := fun v hv => (hfd v hv).continuousWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
    (f' := fun v => (-1 : ℝ) • (W (r - v) r * A (r - v))) (δ := 1) (K := K) (ε := 0)
    (a := 0) (b := r - s) hfc
    (fun v hv => (hfd v ⟨hv.1, hv.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hv.2) (Icc_subset_Icc hv.1 le_rfl)))
    (by simp only [hf, sub_zero, (hW r hr).1]; exact norm_one_le)
    (by
      intro v hv
      rw [norm_smul, norm_neg, norm_one, one_mul, add_zero]
      calc ‖W (r - v) r * A (r - v)‖ ≤ ‖W (r - v) r‖ * ‖A (r - v)‖ := norm_mul_le _ _
        _ ≤ ‖W (r - v) r‖ * K := mul_le_mul_of_nonneg_left
            (hK _ (hmaps ⟨hv.1, hv.2.le⟩)) (norm_nonneg _)
        _ = K * ‖f v‖ := by rw [mul_comm])
    (r - s) ⟨by linarith, le_rfl⟩
  rw [gronwallBound_ε0, one_mul, sub_zero] at hg
  simpa [hf] using hg

/-- continuity of `s ↦ W(t, s)` -/
private lemma tcont2 (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun s => W t s) (Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have heq : ∀ s ∈ Icc 0 T, W t s = Ring.inverse (W s 0) * W t 0 := by
    intro s hs
    rw [tcomp A T K W hW hK h0 hs t ht]
    congr 1
    have h1 := tinv A T K W hW hK h0 hs
    have : (W s 0)⁻¹ = W 0 s := Matrix.inv_eq_left_inv h1
    rw [← this, Matrix.nonsing_inv_eq_ringInverse]
  have hc0 : ContinuousOn (fun s => W s 0) (Icc 0 T) :=
    fun u hu => (tderiv A T W hW h0 hu).continuousWithinAt
  have hci : ContinuousOn (fun s => Ring.inverse (W s 0)) (Icc 0 T) := by
    intro s hs
    let u : (Matrix ι ι ℂ)ˣ := ⟨W s 0, W 0 s, tinv A T K W hW hK hs h0, tinv A T K W hW hK h0 hs⟩
    have := NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => W s 0) (x := s) this (hc0 s hs)
  exact (hci.mul continuousOn_const).congr heq

end trans


section bAux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma entry_derivW {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) (i j : ι) : HasDerivWithinAt (fun s => f s i j) (f' i j) S t :=
  (entryL i j).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma bound_of_cont {A : ℝ → Matrix ι ι ℂ} {T : ℝ} (hA : MatContOn A (Icc 0 T)) :
    ∃ K, ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K := by
  have hc : ContinuousOn A (Icc 0 T) := matcont_of_entries hA
  obtain ⟨K, hK⟩ := (isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨K, hK⟩

private lemma matInt_PQ' (P Q : Matrix ι ι ℂ) (g : ℝ → Matrix ι ι ℂ) (a b : ℝ)
    (hint : ∀ k l, IntervalIntegrable (fun s => g s k l) MeasureTheory.volume a b) :
    matInt (fun τ => P * g τ * Q) a b = P * matInt g a b * Q := by
  ext i j
  simp only [matInt, Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro l _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum]
    · congr 1; apply Finset.sum_congr rfl; intro k _
      rw [intervalIntegral.integral_const_mul]
    · intro k _; exact (hint k l).const_mul _
  · intro l _
    have : IntervalIntegrable (fun s => ∑ k, P i k * g s k l) MeasureTheory.volume a b := by
      have h := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := a) (b := b) Finset.univ
        (fun k _ => (hint k l).const_mul (P i k))
      refine h.congr ?_
      intro s _
      simp only [Finset.sum_apply]
    exact this.mul_const _

private lemma intble_of_contOn {g : ℝ → Matrix ι ι ℂ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (k l : ι) :
    IntervalIntegrable (fun s => g s k l) MeasureTheory.volume a b :=
  (entry_cont hg k l).intervalIntegrable_of_Icc hab

end bAux

section bDeriv

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
  (T KA KB : ℝ) (WA WB : ℝ → ℝ → Matrix ι ι ℂ)

/-- the integrand `Φ(σ) = W_A(0,σ)† C(σ) W_B(0,σ)` -/
private noncomputable def Phi (σ : ℝ) : Matrix ι ι ℂ := (WA 0 σ)ᴴ * C σ * WB 0 σ

private lemma Phi_cont (hT : 0 ≤ T) (hC : MatContOn C (Icc 0 T))
    (hWA : IsTransition A T WA) (hWB : IsTransition B T WB)
    (hKA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ KA) (hKB : ∀ u ∈ Icc 0 T, ‖B u‖ ≤ KB) :
    ContinuousOn (Phi C WA WB) (Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := tcont2 A T KA WA hWA hKA hT h0
  have h2 := tcont2 B T KB WB hWB hKB hT h0
  have h1' : ContinuousOn (fun σ => (WA 0 σ)ᴴ) (Icc 0 T) := by
    have := h1.star
    exact this
  exact (h1'.mul (matcont_of_entries hC)).mul h2

private lemma solXT_eq (hT : 0 ≤ T) (hC : MatContOn C (Icc 0 T))
    (hWA : IsTransition A T WA) (hWB : IsTransition B T WB)
    (hKA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ KA) (hKB : ∀ u ∈ Icc 0 T, ‖B u‖ ≤ KB)
    (u : ℝ) (hu : u ∈ Icc 0 T) :
    solXT C D WA WB u = (WA u 0)ᴴ * (D + matInt (Phi C WA WB) 0 u) * WB u 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hPc := Phi_cont A B C T KA KB WA WB hT hC hWA hWB hKA hKB
  unfold solXT
  have hint : matInt (fun s => (WA u s)ᴴ * C s * WB u s) 0 u =
      (WA u 0)ᴴ * matInt (Phi C WA WB) 0 u * WB u 0 := by
    rw [← matInt_PQ' _ _ _ 0 u (intble_of_contOn hu.1 (hPc.mono (Icc_subset_Icc le_rfl hu.2)))]
    ext i j
    unfold matInt
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hu.1] at hσ
    have hσT : σ ∈ Icc 0 T := ⟨hσ.1, hσ.2.trans hu.2⟩
    simp only
    rw [tcomp A T KA WA hWA hKA h0 hσT u hu, tcomp B T KB WB hWB hKB h0 hσT u hu]
    simp only [Phi, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hint, Matrix.mul_add, Matrix.add_mul]

private lemma G_deriv (hT : 0 ≤ T) (hC : MatContOn C (Icc 0 T))
    (hWA : IsTransition A T WA) (hWB : IsTransition B T WB)
    (hKA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ KA) (hKB : ∀ u ∈ Icc 0 T, ‖B u‖ ≤ KB)
    (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => matInt (Phi C WA WB) 0 u) (Phi C WA WB s) (Icc 0 T) s := by
  have hPc := Phi_cont A B C T KA KB WA WB hT hC hWA hWB hKA hKB
  set Φc : ℝ → Matrix ι ι ℂ := fun σ => Phi C WA WB (projIcc 0 T hT σ) with hΦc
  have hΦcc : Continuous Φc := hPc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun σ => (projIcc 0 T hT σ).2)
  have hΦeq : ∀ σ ∈ Icc 0 T, Φc σ = Phi C WA WB σ := by
    intro σ hσ; simp only [hΦc, projIcc_of_mem hT hσ]
  apply mat_of_entries
  intro i j
  have hce : Continuous (fun σ => Φc σ i j) := (entryL i j).continuous.comp hΦcc
  have hd := intervalIntegral.integral_hasDerivAt_right (hce.intervalIntegrable 0 s)
    (hce.stronglyMeasurableAtFilter _ _) hce.continuousAt
  have hd' := hd.hasDerivWithinAt (s := Icc 0 T)
  rw [hΦeq s hs] at hd'
  apply hd'.congr
  · intro u hu
    unfold matInt
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hu.1] at hσ
    simp only
    rw [hΦeq σ ⟨hσ.1, hσ.2.trans hu.2⟩]
  · unfold matInt
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hs.1] at hσ
    simp only
    rw [hΦeq σ ⟨hσ.1, hσ.2.trans hs.2⟩]

private lemma X_deriv (hT : 0 ≤ T) (hC : MatContOn C (Icc 0 T))
    (hWA : IsTransition A T WA) (hWB : IsTransition B T WB)
    (hKA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ KA) (hKB : ∀ u ∈ Icc 0 T, ‖B u‖ ≤ KB)
    (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (solXT C D WA WB)
      ((A s)ᴴ * solXT C D WA WB s + solXT C D WA WB s * B s + C s) (Icc 0 T) s := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hP : HasDerivWithinAt (fun u => (WA u 0)ᴴ) ((A s)ᴴ * (WA s 0)ᴴ) (Icc 0 T) s := by
    have := (tderiv A T WA hWA h0 hs).star
    rw [star_mul] at this
    exact this
  have hQ := tderiv B T WB hWB h0 hs
  have hG := (G_deriv A B C T KA KB WA WB hT hC hWA hWB hKA hKB s hs).const_add D
  have hX := (hP.mul hG).mul hQ
  have hval : (A s)ᴴ * (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) * WB s 0 +
      (WA s 0)ᴴ * Phi C WA WB s * WB s 0 +
      (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) * (WB s 0 * B s) =
      (A s)ᴴ * solXT C D WA WB s + solXT C D WA WB s * B s + C s := by
    rw [solXT_eq A B C D T KA KB WA WB hT hC hWA hWB hKA hKB s hs]
    have hPhi : (WA s 0)ᴴ * Phi C WA WB s * WB s 0 = C s := by
      unfold Phi
      have h1 := tinv A T KA WA hWA hKA h0 hs
      have h2 := tinv B T KB WB hWB hKB h0 hs
      calc (WA s 0)ᴴ * ((WA 0 s)ᴴ * C s * WB 0 s) * WB s 0
          = (WA 0 s * WA s 0)ᴴ * C s * (WB 0 s * WB s 0) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = C s := by rw [h1, h2, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hPhi]
    simp only [Matrix.mul_assoc]
    abel
  have hX' : HasDerivWithinAt (fun u => (WA u 0)ᴴ * (D + matInt (Phi C WA WB) 0 u) * WB u 0)
      ((A s)ᴴ * solXT C D WA WB s + solXT C D WA WB s * B s + C s) (Icc 0 T) s := by
    rw [← hval]
    have e : (A s)ᴴ * (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) * WB s 0 +
      (WA s 0)ᴴ * Phi C WA WB s * WB s 0 +
      (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) * (WB s 0 * B s) =
      ((A s)ᴴ * (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) +
        (WA s 0)ᴴ * Phi C WA WB s) * WB s 0 +
      (WA s 0)ᴴ * (D + matInt (Phi C WA WB) 0 s) * (WB s 0 * B s) := by
      rw [Matrix.add_mul]
    rw [e]
    exact hX
  exact hX'.congr (fun u hu => solXT_eq A B C D T KA KB WA WB hT hC hWA hWB hKA hKB u hu)
    (solXT_eq A B C D T KA KB WA WB hT hC hWA hWB hKA hKB s hs)

end bDeriv

section bSplit

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
  (T KA KB : ℝ) (WA WB : ℝ → ℝ → Matrix ι ι ℂ)

private lemma split14 (hT : 0 ≤ T) (hC : MatContOn C (Icc 0 T))
    (hWA : IsTransition A T WA) (hWB : IsTransition B T WB)
    (hKA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ KA) (hKB : ∀ u ∈ Icc 0 T, ‖B u‖ ≤ KB) (M : ℕ) (hM : 1 ≤ M) :
    matInt (fun s => (WA T s)ᴴ * C s * WB T s) 0 T =
      ∑ m ∈ Finset.range M, (WA T ((m + 1) * (T / M)))ᴴ * ICT C WA WB (T / M) m *
        WB T ((m + 1) * (T / M)) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set h := T / M with hh
  have hh0 : 0 ≤ h := div_nonneg hT hMR.le
  have hMh : (M : ℝ) * h = T := by rw [hh]; field_simp
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hCc : ContinuousOn C (Icc 0 T) := matcont_of_entries hC
  set F : ℝ → Matrix ι ι ℂ := fun s => (WA T s)ᴴ * C s * WB T s with hF
  have hFc : ContinuousOn F (Icc 0 T) := by
    have h1 := tcont2 A T KA WA hWA hKA hT hTmem
    have h2 := tcont2 B T KB WB hWB hKB hT hTmem
    have h1' : ContinuousOn (fun σ => (WA T σ)ᴴ) (Icc 0 T) := h1.star
    exact (h1'.mul hCc).mul h2
  have hmem : ∀ m : ℕ, m < M → ∀ τ ∈ Icc 0 h, (m : ℝ) * h + τ ∈ Icc 0 T := by
    intro m hm τ hτ
    have hm1 : ((m : ℝ) + 1) ≤ M := by exact_mod_cast hm
    constructor
    · have : 0 ≤ (m : ℝ) * h := by positivity
      linarith [hτ.1]
    · rw [← hMh]; nlinarith [hτ.2]
  have hrmem : ∀ m : ℕ, m < M → ((m : ℝ) + 1) * h ∈ Icc 0 T := by
    intro m hm
    have hm1 : ((m : ℝ) + 1) ≤ M := by exact_mod_cast hm
    exact ⟨by positivity, by rw [← hMh]; nlinarith⟩
  -- one piece
  have hpiece : ∀ m : ℕ, m < M →
      matInt F ((m : ℝ) * h) ((m : ℝ) * h + h) =
        (WA T ((m + 1) * h))ᴴ * ICT C WA WB h m * WB T ((m + 1) * h) := by
    intro m hm
    set r := ((m : ℝ) + 1) * h with hr
    have hshift : matInt F ((m : ℝ) * h) ((m : ℝ) * h + h) =
        matInt (fun τ => F ((m : ℝ) * h + τ)) 0 h := by
      ext i j
      unfold matInt
      have := intervalIntegral.integral_comp_add_left (fun x => F x i j) ((m : ℝ) * h)
        (a := 0) (b := h)
      rw [this, add_zero]
    rw [hshift]
    -- the ICT integrand
    set g : ℝ → Matrix ι ι ℂ := fun τ => (WA r ((m : ℝ) * h + τ))ᴴ * C ((m : ℝ) * h + τ) *
      WB r ((m : ℝ) * h + τ) with hg
    have hgc : ContinuousOn g (Icc 0 h) := by
      have hmap : MapsTo (fun τ : ℝ => (m : ℝ) * h + τ) (Icc 0 h) (Icc 0 T) := hmem m hm
      have hc1 := (tcont2 A T KA WA hWA hKA hT (hrmem m hm)).comp
        (continuous_const.add continuous_id).continuousOn hmap
      have hc2 := (tcont2 B T KB WB hWB hKB hT (hrmem m hm)).comp
        (continuous_const.add continuous_id).continuousOn hmap
      have hc3 := hCc.comp (continuous_const.add continuous_id).continuousOn hmap
      exact ((hc1.star).mul hc3).mul hc2
    have hcongr : matInt (fun τ => F ((m : ℝ) * h + τ)) 0 h =
        matInt (fun τ => (WA T r)ᴴ * g τ * WB T r) 0 h := by
      ext i j
      unfold matInt
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hh0] at hτ
      have hσ := hmem m hm τ hτ
      simp only [hF, hg]
      rw [tcomp A T KA WA hWA hKA (hrmem m hm) hσ T hTmem,
        tcomp B T KB WB hWB hKB (hrmem m hm) hσ T hTmem]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rfl
    rw [hcongr, matInt_PQ' _ _ _ 0 h (intble_of_contOn hh0 hgc)]
    rfl
  ext i j
  rw [Matrix.sum_apply]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h)
    (n := M) (f := fun x => F x i j) (μ := MeasureTheory.volume)
    (fun k hk => by
      have hk1 : ((k : ℝ) + 1) ≤ M := by exact_mod_cast hk
      apply intble_of_contOn (by push_cast; nlinarith) (hFc.mono ?_)
      intro x hx
      push_cast at hx
      exact ⟨le_trans (by positivity) hx.1, hx.2.trans (by rw [← hMh]; nlinarith)⟩)
  simp only [Nat.cast_zero, zero_mul] at hadj
  rw [hMh] at hadj
  unfold matInt
  rw [← hadj]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  have := congrArg (fun X => X i j) (hpiece m hm)
  simp only [matInt] at this
  rw [← this]
  congr 1
  push_cast; ring

end bSplit

section bBraket

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma braket_add (u v : ι → ℂ) (P Q : Matrix ι ι ℂ) :
    braket u (P + Q) v = braket u P v + braket u Q v := by
  unfold braket
  rw [Matrix.add_mulVec, dotProduct_add]

private lemma braket_sum {α : Type} (u v : ι → ℂ) (s : Finset α) (F : α → Matrix ι ι ℂ) :
    braket u (∑ m ∈ s, F m) v = ∑ m ∈ s, braket u (F m) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [braket]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, braket_add, ih]

private lemma braket_smul (u v : ι → ℂ) (c : ℂ) (P : Matrix ι ι ℂ) :
    braket u (c • P) v = c * braket u P v := by
  unfold braket
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma braket_conjP (P Q N : Matrix ι ι ℂ) (ϕ ψ : ι → ℂ) :
    braket ϕ (Pᴴ * N * Q) ψ = braket (P *ᵥ ϕ) N (Q *ᵥ ψ) := by
  unfold braket
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

private lemma rhs_split (M R : ℕ) (u v : Fin (M + R) × ι → ℂ) (blk : Fin (M + R) → Matrix ι ι ℂ) :
    star u ⬝ᵥ ((fun p q => if p.1 = q.1 then blk p.1 p.2 q.2 else 0 :
      Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ) *ᵥ v) =
      ∑ m, braket (fun i => u (m, i)) (blk m) (fun j => v (m, j)) := by
  simp only [dotProduct, Matrix.mulVec, braket, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro i _
  congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hb]
  · simp

end bBraket

section bFinal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma rhs_eval (C : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (WA WB : ℝ → ℝ → Matrix ι ι ℂ)
    (T : ℝ) (M R : ℕ) (hR : 1 ≤ R) (ϕ ψ : ι → ℂ) :
    star (histRev WA T M R ϕ) ⬝ᵥ (IbigT C D WA WB T M R *ᵥ histRev WB T M R ψ) =
      braket (WA T 0 *ᵥ ϕ) D (WB T 0 *ᵥ ψ) +
      ∑ m ∈ Finset.range M, braket (WA T (((m + 1 : ℕ) : ℝ) * T / M) *ᵥ ϕ) (ICT C WA WB (T / M) m)
        (WB T (((m + 1 : ℕ) : ℝ) * T / M) *ᵥ ψ) := by
  set blk : Fin (M + R) → Matrix ι ι ℂ := fun p =>
    if (p : ℕ) < R then ((R : ℂ)⁻¹) • D else ICT C WA WB (T / M) ((p : ℕ) - R) with hblk
  have hI : IbigT C D WA WB T M R = (fun p q => if p.1 = q.1 then blk p.1 p.2 q.2 else 0 :
      Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ) := by
    ext p q
    simp only [IbigT, hblk]
    split_ifs <;> simp [div_eq_inv_mul]
  rw [hI, rhs_split]
  set g : ℕ → ℂ := fun p => braket
    (if p < R then WA T 0 *ᵥ ϕ else WA T (((p + 1 - R : ℕ) : ℝ) * T / M) *ᵥ ϕ)
    (if p < R then ((R : ℂ)⁻¹) • D else ICT C WA WB (T / M) (p - R))
    (if p < R then WB T 0 *ᵥ ψ else WB T (((p + 1 - R : ℕ) : ℝ) * T / M) *ᵥ ψ) with hg
  have hsum : ∀ m : Fin (M + R), braket (fun i => histRev WA T M R ϕ (m, i)) (blk m)
      (fun j => histRev WB T M R ψ (m, j)) = g m := by
    intro m
    simp only [hg, hblk, histRev]
    by_cases h : (m : ℕ) < R
    · simp only [h, if_true]
    · simp only [h, if_false]
  rw [Finset.sum_congr rfl (fun m _ => hsum m), Fin.sum_univ_eq_sum_range g (M + R),
    add_comm M R, Finset.sum_range_add]
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have h1 : ∑ p ∈ Finset.range R, g p = braket (WA T 0 *ᵥ ϕ) D (WB T 0 *ᵥ ψ) := by
    have : ∀ p ∈ Finset.range R, g p = (R : ℂ)⁻¹ * braket (WA T 0 *ᵥ ϕ) D (WB T 0 *ᵥ ψ) := by
      intro p hp
      rw [Finset.mem_range] at hp
      simp only [hg, hp, if_true]
      rw [braket_smul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hR0, one_mul]
  have h2 : ∀ m ∈ Finset.range M, g (R + m) =
      braket (WA T (((m + 1 : ℕ) : ℝ) * T / M) *ᵥ ϕ) (ICT C WA WB (T / M) m)
        (WB T (((m + 1 : ℕ) : ℝ) * T / M) *ᵥ ψ) := by
    intro m _
    have hn : ¬ (R + m < R) := by omega
    have he1 : R + m + 1 - R = m + 1 := by omega
    have he2 : R + m - R = m := by omega
    simp only [hg, hn, if_false, he1, he2]
  rw [h1, Finset.sum_congr rfl h2]

end bFinal

/-- **Eqs. (B12), (B14), (B27)** (arXiv:2605.16195v1, pp. 29-31). Let `A, B, C` be continuous on
`[0,T]`, `D` constant, and `W_A, W_B` the transition matrices of (B6)-(B7)
(`∂_t W_A(t,s) = W_A(t,s) A(t)`, `W_A(s,s) = 1`). Then
(B12) `X(s) = W_A(s,0)† D W_B(s,0) + ∫₀ˢ dσ W_A(s,σ)† C(σ) W_B(s,σ)` satisfies `X(0) = D` and
`dX/ds = A†(s) X + X B(s) + C(s)` on `[0,T]` (Eq. (B1));
(B14) for `M ≥ 1`, `h = T/M`, `t_m = mh`:
`∫₀ᵀ ds W_A(T,s)† C(s) W_B(T,s) = ∑_{m<M} W_A(T,t_{m+1})† I_C(t_m) W_B(T,t_{m+1})`;
(B27) for `M, R ≥ 1` and `N_A, N_B > 0`:
`⟨ϕ|X(T)|ψ⟩ = √(N_A N_B) ⟨ϕ̃_hist| I_{C,D} |ψ̃_hist⟩`, with the normalized reverse-order history
states (B15)-(B16) and `I_{C,D}` of (B26). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : ℝ → Matrix ι ι ℂ)
    (D : Matrix ι ι ℂ) (T : ℝ) (hT : 0 ≤ T) (hA : MatContOn A (Set.Icc 0 T))
    (hB : MatContOn B (Set.Icc 0 T)) (hC : MatContOn C (Set.Icc 0 T))
    (WA WB : ℝ → ℝ → Matrix ι ι ℂ) (hWA : IsTransition A T WA) (hWB : IsTransition B T WB) :
    solXT C D WA WB 0 = D ∧
    (∀ s ∈ Set.Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => solXT C D WA WB u i j)
      (((A s)ᴴ * solXT C D WA WB s + solXT C D WA WB s * B s + C s) i j) (Set.Icc 0 T) s) ∧
    (∀ M : ℕ, 1 ≤ M →
      matInt (fun s => (WA T s)ᴴ * C s * WB T s) 0 T =
        ∑ m ∈ Finset.range M, (WA T ((m + 1) * (T / M)))ᴴ * ICT C WA WB (T / M) m *
          WB T ((m + 1) * (T / M))) ∧
    (∀ (M R : ℕ) (ϕ ψ : ι → ℂ), 1 ≤ M → 1 ≤ R →
      0 < normHistT WA T M R ϕ → 0 < normHistT WB T M R ψ →
      braket ϕ (solXT C D WA WB T) ψ =
        (Real.sqrt (normHistT WA T M R ϕ * normHistT WB T M R ψ) : ℂ) *
          (star (((Real.sqrt (normHistT WA T M R ϕ))⁻¹ : ℂ) • histRev WA T M R ϕ) ⬝ᵥ
            (IbigT C D WA WB T M R *ᵥ
              (((Real.sqrt (normHistT WB T M R ψ))⁻¹ : ℂ) • histRev WB T M R ψ)))) := by
  obtain ⟨KA, hKA⟩ := bound_of_cont hA
  obtain ⟨KB, hKB⟩ := bound_of_cont hB
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold solXT
    have hm : matInt (fun s => (WA 0 s)ᴴ * C s * WB 0 s) 0 0 = 0 := by
      ext i j; simp [matInt]
    rw [hm, (hWA 0 h0).1, (hWB 0 h0).1]
    simp
  · intro s hs i j
    exact entry_derivW (X_deriv A B C D T KA KB WA WB hT hC hWA hWB hKA hKB s hs) i j
  · intro M hM
    exact split14 A B C T KA KB WA WB hT hC hWA hWB hKA hKB M hM
  · intro M R ϕ ψ hM hR hNA hNB
    have ha : 0 < Real.sqrt (normHistT WA T M R ϕ) := Real.sqrt_pos.2 hNA
    have hb : 0 < Real.sqrt (normHistT WB T M R ψ) := Real.sqrt_pos.2 hNB
    have haC : ((Real.sqrt (normHistT WA T M R ϕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hbC : ((Real.sqrt (normHistT WB T M R ψ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Real.sqrt_mul hNA.le]
    have hst : star (((Real.sqrt (normHistT WA T M R ϕ) : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt (normHistT WA T M R ϕ) : ℝ) : ℂ)⁻¹) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [hst, rhs_eval C D WA WB T M R hR ϕ ψ]
    have hcancel : ∀ X : ℂ, ((Real.sqrt (normHistT WA T M R ϕ) * Real.sqrt (normHistT WB T M R ψ) : ℝ) : ℂ) *
        ((((Real.sqrt (normHistT WA T M R ϕ) : ℝ) : ℂ)⁻¹) *
          ((((Real.sqrt (normHistT WB T M R ψ) : ℝ) : ℂ)⁻¹) * X)) = X := by
      intro X
      push_cast
      field_simp
    rw [hcancel]
    unfold solXT
    rw [braket_add, braket_conjP, split14 A B C T KA KB WA WB hT hC hWA hWB hKA hKB M hM, braket_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [braket_conjP]
    have e : ((m : ℝ) + 1) * (T / M) = (((m + 1 : ℕ) : ℝ) * T / M) := by push_cast; ring
    rw [e]
