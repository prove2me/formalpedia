-- Prove2me | solution 1 for ChainMapGadgets.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:25:14.660721+00:00
-- url     : https://prove2.me/submissions/8e1c968f-2a85-45d7-a99b-2bd95d56b20f

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_779fa344

/-- Column-wise decomposition: if every column of `M` lies in `range P ⊔ span (rows of L)`,
then `M = P * β + Lᵀ * G` for some matrices `G`, `β`. -/
theorem decomp_aux {m k l q : Type*} [Fintype m] [Fintype k] [Fintype q]
    (P : Matrix m k (ZMod 2)) (L : Matrix q m (ZMod 2)) (M : Matrix m l (ZMod 2))
    (h : ∀ j, (fun r => M r j) ∈
      LinearMap.range (mulVecLin P) ⊔ Submodule.span (ZMod 2) (Set.range fun i => L i)) :
    ∃ (G : Matrix q l (ZMod 2)) (β : Matrix k l (ZMod 2)), M = P * β + Lᵀ * G := by
  have h' : ∀ j, ∃ (w : k → ZMod 2) (g : q → ZMod 2),
      P *ᵥ w + ∑ i, g i • L i = fun r => M r j := by
    intro j
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (h j)
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hz
    exact ⟨w, g, hyz⟩
  choose w g hwg using h'
  refine ⟨Matrix.of fun i j => g j i, Matrix.of fun s j => w j s, ?_⟩
  ext r j
  have := congrFun (hwg j) r
  rw [← this]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end P2M_779fa344

theorem solution (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB)
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ1 : γ1 ∈ Hom1 B A) :
    Omega A LXA LZA * GammaZ B A LZA LZB γ1 = (GammaX B A LXA LXB γ1)ᵀ * Omega B LXB LZB ∧
      (Omega A LXA LZA = 1 → Omega B LXB LZB = 1 →
        GammaZ B A LZA LZB γ1 = (GammaX B A LXA LXB γ1)ᵀ) := by
  -- chain map data
  obtain ⟨γ2, γ0, h2, h1⟩ : ∃ (γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2))
      (γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)),
      A.HZᵀ * γ2 = γ1 * B.HZᵀ ∧ A.HX * γ1 = γ0 * B.HX := by
    obtain ⟨⟨γ2, γ1', γ0⟩, ⟨h1, h2⟩, hproj⟩ := hγ1
    change γ1' = γ1 at hproj
    subst γ1'
    exact ⟨γ2, γ0, h1, h2⟩
  -- existence of the Z-decomposition
  have hexZ : ∃ (G : Matrix (Fin kA) (Fin kB) (ZMod 2)) (β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2)),
      γ1 * LZBᵀ = A.HZᵀ * β + LZAᵀ * G := by
    apply P2M_779fa344.decomp_aux
    intro j
    have hcol : (fun r => (γ1 * LZBᵀ) r j) = γ1 *ᵥ LZB j := by
      ext r
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    change γ1 *ᵥ LZB j ∈ A.boundaries ⊔ Submodule.span (ZMod 2) (Set.range fun i => LZA i)
    rw [hLZA.2.1]
    have hv : B.HX *ᵥ LZB j = 0 := hLZB.1 j
    change A.HX *ᵥ (γ1 *ᵥ LZB j) = 0
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, hv, mulVec_zero]
  -- existence of the X-decomposition
  have hexX : ∃ (G : Matrix (Fin kB) (Fin kA) (ZMod 2)) (β : Matrix (Fin B.rX) (Fin kA) (ZMod 2)),
      γ1ᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * G := by
    apply P2M_779fa344.decomp_aux
    intro j
    have hcol : (fun r => (γ1ᵀ * LXAᵀ) r j) = γ1ᵀ *ᵥ LXA j := by
      ext r
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    change γ1ᵀ *ᵥ LXA j ∈ B.coboundaries ⊔ Submodule.span (ZMod 2) (Set.range fun i => LXB i)
    rw [hLXB.2.1]
    have hv : A.HZ *ᵥ LXA j = 0 := hLXA.1 j
    change B.HZ *ᵥ (γ1ᵀ *ᵥ LXA j) = 0
    have hT : B.HZ * γ1ᵀ = γ2ᵀ * A.HZ := by
      have := congrArg Matrix.transpose h2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at this
      exact this.symm
    rw [mulVec_mulVec, hT, ← mulVec_mulVec, hv, mulVec_zero]
  -- the chosen decompositions
  obtain ⟨βZ, eZ⟩ : ∃ β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2),
      γ1 * LZBᵀ = A.HZᵀ * β + LZAᵀ * GammaZ B A LZA LZB γ1 := by
    unfold GammaZ
    rw [dif_pos hexZ]
    exact hexZ.choose_spec
  obtain ⟨βX, eX⟩ : ∃ β : Matrix (Fin B.rX) (Fin kA) (ZMod 2),
      γ1ᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * GammaX B A LXA LXB γ1 := by
    unfold GammaX
    rw [dif_pos hexX]
    exact hexX.choose_spec
  -- orthogonality relations
  have hOA : LXA * A.HZᵀ = 0 := by
    ext i r
    have hv : A.HZ *ᵥ LXA i = 0 := hLXA.1 i
    have := congrFun hv r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  have hOB : B.HX * LZBᵀ = 0 := by
    ext s j
    have hv : B.HX *ᵥ LZB j = 0 := hLZB.1 j
    have := congrFun hv s
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have key : Omega A LXA LZA * GammaZ B A LZA LZB γ1 =
      (GammaX B A LXA LXB γ1)ᵀ * Omega B LXB LZB := by
    unfold Omega
    calc LXA * LZAᵀ * GammaZ B A LZA LZB γ1
        = LXA * (A.HZᵀ * βZ + LZAᵀ * GammaZ B A LZA LZB γ1) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc LXA A.HZᵀ, hOA, Matrix.zero_mul, zero_add,
            Matrix.mul_assoc]
      _ = LXA * (γ1 * LZBᵀ) := by rw [eZ]
      _ = (γ1ᵀ * LXAᵀ)ᵀ * LZBᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
      _ = (B.HXᵀ * βX + LXBᵀ * GammaX B A LXA LXB γ1)ᵀ * LZBᵀ := by rw [eX]
      _ = (GammaX B A LXA LXB γ1)ᵀ * (LXB * LZBᵀ) := by
          rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.add_mul,
            Matrix.mul_assoc, hOB, Matrix.mul_zero, zero_add, Matrix.mul_assoc]
  refine ⟨key, ?_⟩
  intro hA hB
  have := key
  rw [hA, hB, Matrix.one_mul, Matrix.mul_one] at this
  exact this
