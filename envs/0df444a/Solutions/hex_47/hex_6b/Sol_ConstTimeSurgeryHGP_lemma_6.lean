-- Prove2me | solution 1 for ConstTimeSurgeryHGP.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:38:12.550461+00:00
-- url     : https://prove2.me/submissions/5c84e941-0052-4791-a965-0147bbf7fd62

import Mathlib

open scoped Kronecker

theorem solution {M m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (c : Fin n → ZMod 2)
    (hc0 : c ≠ 0) (hker : LinearMap.ker H.mulVecLin = Submodule.span (ZMod 2) {c})
    (b : Module.Basis (Fin M) (ZMod 2) (Fin M → ZMod 2)) :
    LinearMap.ker ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ H).mulVecLin =
        Submodule.span (ZMod 2) (Set.range fun j => fun p : Fin M × Fin n => b j p.1 * c p.2) ∧
      LinearIndependent (ZMod 2) (fun j => fun p : Fin M × Fin n => b j p.1 * c p.2) := by
  set w : Fin M → (Fin M × Fin n → ZMod 2) := fun j p => b j p.1 * c p.2 with hw
  -- `(I ⊗ H) v` evaluated at `(i, r)` is `H` applied to the slice `v (i, ·)`
  have hslice : ∀ (v : Fin M × Fin n → ZMod 2) (i : Fin M) (r : Fin m),
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ H).mulVec v (i, r) =
        H.mulVec (fun k => v (i, k)) r := by
    intro v i r
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  have hmem : ∀ v, v ∈ LinearMap.ker ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ H).mulVecLin ↔
      ∀ i, (fun k => v (i, k)) ∈ LinearMap.ker H.mulVecLin := by
    intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h i
      ext r
      rw [← hslice]
      exact congrFun h (i, r)
    · intro h
      ext ⟨i, r⟩
      rw [hslice]
      exact congrFun (h i) r
  have hc : c ∈ LinearMap.ker H.mulVecLin := hker ▸ Submodule.mem_span_singleton_self c
  obtain ⟨k0, hk0⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    exact hc0 (funext fun k => by_contra fun hk => h ⟨k, hk⟩)
  have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hck0 : c k0 = 1 := hz _ hk0
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro v hv
    rw [hmem] at hv
    have hv' : ∀ i, ∃ a : ZMod 2, a • c = fun k => v (i, k) := fun i =>
      Submodule.mem_span_singleton.mp (hker ▸ hv i)
    choose a ha using hv'
    have hrepr : v = ∑ j, (b.repr a j) • w j := by
      ext ⟨i, k⟩
      have h1 := congrFun (ha i) k
      have h2 := congrFun (b.sum_repr a) i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1 h2 ⊢
      rw [← h1, ← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [hw]; ring
    rw [hrepr]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, hmem]
    intro i
    have : (fun k => w j (i, k)) = b j i • c := by
      ext k
      simp [hw, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hc
  · rw [Fintype.linearIndependent_iff]
    intro α hα
    have hrow : ∑ j, α j • b j = 0 := by
      ext i
      have := congrFun hα (i, k0)
      simpa [Finset.sum_apply, hw, hck0] using this
    exact Fintype.linearIndependent_iff.mp b.linearIndependent α hrow
