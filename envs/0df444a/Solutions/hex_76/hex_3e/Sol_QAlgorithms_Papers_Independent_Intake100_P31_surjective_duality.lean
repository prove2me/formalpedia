-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P31.surjective_duality
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:49:21.286496+00:00
-- url     : https://prove2.me/submissions/bbd79836-bc09-4971-b2e3-a266715bf6a8

import Definitions.hex_7f.hex_1e.Def_QAlgorithms_Papers_Independent_Intake100_P31

open QAlgorithms QAlgorithms.Papers.Independent.Intake100.P31 Matrix

theorem hashdual_mem_binDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) : x ∈ binDual C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 := Iff.rfl

theorem hashdual_binDual_eq_comap {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    binDual C =
      C.dualAnnihilator.comap (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap := by
  ext x
  rw [hashdual_mem_binDual, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  simp only [LinearEquiv.coe_coe, dotProductEquiv_apply_apply]
  exact forall₂_congr fun c _ => by rw [dotProduct_comm]

theorem hashdual_finrank_binDual_add {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (binDual C) + Module.finrank (ZMod 2) C = n := by
  have h1 : Module.finrank (ZMod 2) (binDual C) =
      Module.finrank (ZMod 2) C.dualAnnihilator := by
    rw [hashdual_binDual_eq_comap, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.finrank_map_eq]
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  rw [Module.finrank_fin_fun] at h2
  omega

theorem hashdual_finrank_ker_of_surjective {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hA : Function.Surjective (Matrix.toLin' A)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' A)) = n - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [LinearMap.range_eq_top.mpr hA, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  omega

theorem hashdual_row_mem_binDual_ker {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (i : Fin k) : A i ∈ binDual (LinearMap.ker (Matrix.toLin' A)) := by
  intro c hc
  have : (A *ᵥ c) i = 0 := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hc
    rw [hc]; rfl
  rw [dotProduct_comm]
  exact this

theorem hashdual_range_transpose_le_binDual_ker {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    LinearMap.range (Matrix.toLin' A.transpose) ≤
      binDual (LinearMap.ker (Matrix.toLin' A)) := by
  rintro _ ⟨v, rfl⟩ c hc
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hc
  rw [Matrix.toLin'_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hc,
    zero_dotProduct]

theorem hashdual_finrank_range_transpose {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hA : Function.Surjective (Matrix.toLin' A)) :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' A.transpose)) = k := by
  have h1 : A.transpose.rank = A.rank := Matrix.rank_transpose A
  have h2 : A.rank = k := by
    unfold Matrix.rank
    rw [show A.mulVecLin = Matrix.toLin' A from rfl, LinearMap.range_eq_top.mpr hA,
      finrank_top, Module.finrank_fin_fun]
  rw [← h1] at h2
  exact h2

theorem solution {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (N : Matrix (Fin (n - m)) (Fin n) (ZMod 2))
    (hM : Function.Surjective (Matrix.toLin' M))
    (hN : Function.Surjective (Matrix.toLin' N)) :
    (LinearMap.ker (Matrix.toLin' M) = binDual (LinearMap.ker (Matrix.toLin' N)) ↔
      M * N.transpose = 0) := by
  constructor
  · intro h
    ext j i
    have hi : N i ∈ LinearMap.ker (Matrix.toLin' M) := h ▸ hashdual_row_mem_binDual_ker N i
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hi
    have := congrFun hi j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · intro h
    have hR : LinearMap.range (Matrix.toLin' N.transpose) ≤ LinearMap.ker (Matrix.toLin' M) := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h,
        Matrix.zero_mulVec]
    have dR := hashdual_finrank_range_transpose N hN
    have dM := hashdual_finrank_ker_of_surjective M hM
    have dN := hashdual_finrank_ker_of_surjective N hN
    have dD := hashdual_finrank_binDual_add (LinearMap.ker (Matrix.toLin' N))
    have e1 := Submodule.eq_of_le_of_finrank_eq hR (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (hashdual_range_transpose_le_binDual_ker N)
      (by omega)
    rw [← e1, e2]
