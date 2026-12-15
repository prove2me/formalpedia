-- Prove2me | solution 1 for LoPopescuCC.Dilution.schmidt_decomposition_eigen
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:53:16.84947+00:00
-- url     : https://prove2.me/submissions/5d54d98b-7305-4a0e-8306-d1c94dae1eef

import Mathlib
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Matrix ComplexConjugate

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : EuclideanSpace ℂ (a × b)) (hψ : QAlgorithms.IsState ψ) : ∃ (r : ℕ) (lam : Fin r → ℝ) (α : Fin r → EuclideanSpace ℂ a) (β : Fin r → EuclideanSpace ℂ b), (∀ i, 0 < lam i) ∧ Orthonormal ℂ α ∧ Orthonormal ℂ β ∧ ψ = ∑ i, (Real.sqrt (lam i) : ℂ) • QAlgorithms.tensorVec (α i) (β i) ∧ (∀ i x, (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ) *ᵥ (fun z => α i z)) x = (lam i : ℂ) * α i x) ∧ (∀ i y, (QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ) *ᵥ (fun z => β i z)) y = (lam i : ℂ) * β i y) ∧ r = (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)).rank ∧ r ≤ min (Fintype.card a) (Fintype.card b) := by
  classical
  set A := QAlgorithms.traceRight (QAlgorithms.pureDensity ψ) with hAdef
  set B := QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ) with hBdef
  set M : Matrix a b ℂ := Matrix.of fun x y => ψ (x, y) with hM
  have hAM : A = M * Mᴴ := by
    ext j k
    simp [hAdef, hM, QAlgorithms.traceRight, QAlgorithms.pureDensity, Matrix.mul_apply]
  have hA : A.IsHermitian := by rw [hAM]; exact Matrix.isHermitian_mul_conjTranspose_self M
  have hAentry : ∀ x x', A x x' = ∑ h, ψ (x, h) * conj (ψ (x', h)) := by
    intro x x'; simp [hAdef, QAlgorithms.traceRight, QAlgorithms.pureDensity]
  have hBentry : ∀ y y', B y y' = ∑ x, ψ (x, y) * conj (ψ (x, y')) := by
    intro y y'; simp [hBdef, QAlgorithms.traceLeft, QAlgorithms.pureDensity]
  set u := hA.eigenvectorBasis with hu
  set ev := hA.eigenvalues with hev
  have hAu : ∀ s x, ∑ x', A x x' * u s x' = (ev s : ℂ) * u s x := by
    intro s x
    have := congrFun (hA.mulVec_eigenvectorBasis s) x
    simpa [Matrix.mulVec, dotProduct, hu, hev] using this
  set w : a → b → ℂ := fun s y => ∑ x, conj (u s x) * ψ (x, y) with hw
  -- F1
  have F1 : ∀ s t, ∑ y, conj (w s y) * w t y = (ev s : ℂ) * (if t = s then 1 else 0) := by
    intro s t
    have hon := orthonormal_iff_ite.mp u.orthonormal t s
    simp only [PiLp.inner_apply, RCLike.inner_apply] at hon
    have e1 : ∑ y, conj (w s y) * w t y =
        ∑ x', conj (u t x') * ∑ x, A x' x * u s x := by
      simp only [hw, hAentry, map_sum, map_mul, Complex.conj_conj, 
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e1]
    simp only [hAu]
    rw [← hon, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have F2 : ∀ s, (ev s = ∑ y, Complex.normSq (w s y)) := by
    intro s
    have h := F1 s s
    simp only [if_true, mul_one] at h
    apply Complex.ofReal_injective
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have hev0 : ∀ s, 0 ≤ ev s := fun s => by
    rw [F2 s]; exact Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  have hw0 : ∀ s, ev s = 0 → ∀ y, w s y = 0 := by
    intro s hs y
    rw [F2 s] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (w s y))).mp hs y
      (Finset.mem_univ y)
    exact Complex.normSq_eq_zero.mp this
  have F3 : ∀ x y, ψ (x, y) = ∑ s, u s x * w s y := by
    intro x y
    have h := congrArg (fun v : EuclideanSpace ℂ a => v x)
      (u.sum_repr' (WithLp.toLp 2 (fun x => ψ (x, y))))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hw, Finset.sum_mul]
    rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    ring
  have F4 : ∀ s y, ∑ y', B y y' * w s y' = (ev s : ℂ) * w s y := by
    intro s y
    have hc : ∀ x, (ev s : ℂ) * conj (u s x) = ∑ x', (∑ h, conj (ψ (x, h)) * ψ (x', h)) * conj (u s x') := by
      intro x
      have := congrArg conj (hAu s x)
      simp only [map_sum, map_mul, Complex.conj_ofReal, hAentry, Complex.conj_conj] at this
      rw [← this]
    have e2 : (ev s : ℂ) * w s y = ∑ x, ψ (x, y) * ((ev s : ℂ) * conj (u s x)) := by
      simp only [hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e2]
    simp only [hc, hBentry, hw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  set S := Finset.univ.filter (fun s => ev s ≠ 0) with hS
  set e := S.equivFin with he
  set idx : Fin S.card → a := fun i => (e.symm i).1 with hidx
  have idx_inj : Function.Injective idx := Subtype.val_injective.comp e.symm.injective
  have idx_mem : ∀ i, ev (idx i) ≠ 0 := fun i => (Finset.mem_filter.mp (e.symm i).2).2
  have lam_pos : ∀ i, 0 < ev (idx i) := fun i => lt_of_le_of_ne (hev0 _) (Ne.symm (idx_mem i))
  have sum_idx : ∀ f : a → ℂ, (∀ s, ev s = 0 → f s = 0) → ∑ i, f (idx i) = ∑ s, f s := by
    intro f hf
    rw [Equiv.sum_comp e.symm (fun s : S => f s.1), Finset.sum_coe_sort S f, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rfl
    · exact (hf s (not_not.mp h)).symm
  set c : Fin S.card → ℂ := fun i => ((Real.sqrt (ev (idx i)))⁻¹ : ℝ) with hc
  refine ⟨S.card, fun i => ev (idx i), fun i => u (idx i),
    fun i => c i • WithLp.toLp 2 (w (idx i)), lam_pos, u.orthonormal.comp idx idx_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [inner_smul_left, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
      PiLp.toLp_apply]
    have h' : ∑ x, w (idx j) x * conj (w (idx i) x) =
        (ev (idx i) : ℂ) * if idx j = idx i then 1 else 0 := by
      rw [← F1]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h']
    by_cases hij : i = j
    · subst hij
      have hr : ((Real.sqrt (ev (idx i)))⁻¹ * (Real.sqrt (ev (idx i)))⁻¹ * ev (idx i) : ℝ) = 1 := by
        have := Real.sq_sqrt (hev0 (idx i))
        have hp : 0 < Real.sqrt (ev (idx i)) := Real.sqrt_pos.mpr (lam_pos i)
        field_simp
        linarith
      simp only [hc, if_true, Complex.conj_ofReal, mul_one]
      rw [← mul_assoc]
      exact_mod_cast hr
    · simp [hij, idx_inj.ne (Ne.symm hij)]
  · have hterm : ∀ i : Fin S.card, (Real.sqrt (ev (idx i)) : ℂ) * c i = 1 := by
      intro i
      have hp : 0 < Real.sqrt (ev (idx i)) := Real.sqrt_pos.mpr (lam_pos i)
      simp only [hc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one]
    ext ⟨x, y⟩
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      QAlgorithms.tensorVec, PiLp.toLp_apply, PiLp.smul_apply]
    have h2 : ∀ i : Fin S.card, (Real.sqrt (ev (idx i)) : ℂ) * (u (idx i) x * (c i * w (idx i) y)) =
        u (idx i) x * w (idx i) y := by
      intro i
      have := hterm i
      linear_combination (u (idx i) x * w (idx i) y) * this
    simp only [h2]
    rw [sum_idx (fun s => u s x * w s y) (fun s hs => by simp [hw0 s hs y]), F3]
  · intro i x
    have := hAu (idx i) x
    simpa [Matrix.mulVec, dotProduct] using this
  · intro i y
    have := F4 (idx i) y
    simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (c i)]
    rw [← Finset.mul_sum, this]
  · rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  · have h1 : S.card = A.rank := by rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    rw [h1]
    refine le_min (Matrix.rank_le_card_width A) ?_
    rw [hAM]
    exact (Matrix.rank_mul_le_left M Mᴴ).trans (Matrix.rank_le_card_width M)
