-- Prove2me | solution 1 for P07PermutationPreservesPairingAndContractionRanks
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T17:25:34.647574+00:00
-- url     : https://prove2.me/submissions/26b3540b-3012-43ed-bf11-c7d82765657d

import Definitions.hex_c3.hex_ab.Def_P07VariablePermutation
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07FourForm.Permutation
noncomputable def gradedEquiv (σ : Equiv.Perm (Fin 8)) (k : Nat) :
    {s : Support // s.card = k} ≃ {s : Support // s.card = k} where
  toFun p := ⟨p.1.map σ.toEmbedding, by simpa using p.2⟩
  invFun p := ⟨p.1.map σ.symm.toEmbedding, by simpa using p.2⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    simp
  right_inv p := by
    apply Subtype.ext
    ext i
    simp


def contractionMatrix (g : Support → Field) : Matrix Cubic (Fin 8) Field :=
  fun s i => if i ∈ s.1 then 0 else g (insert i s.1)

theorem contraction_matrix_rank (g : Support → Field) :
    (contractionMatrix g).rank = Module.finrank Field (LinearMap.range (contractionLinear g)) := by
  have heq : (contractionMatrix g).mulVecLin = contractionLinear g := by
    ext x s
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, contractionMatrix,
      contractionLinear, ite_mul]
  rw [Matrix.rank, heq]


theorem pairing_rename_rank (g : Support → Field) (σ : Equiv.Perm (Fin 8)) :
    (pairing (rename g σ)).rank = (pairing g).rank := by
  have hm : pairing (rename g σ) =
      (pairing g).submatrix (gradedEquiv σ 2) (gradedEquiv σ 2) := by
    ext p q
    simp [pairing, rename, gradedEquiv, Finset.disjoint_map, Finset.map_union]
  rw [hm, Matrix.rank_submatrix]

theorem contraction_rename_rank (g : Support → Field) (σ : Equiv.Perm (Fin 8)) :
    Module.finrank Field (LinearMap.range (contractionLinear (rename g σ))) =
      Module.finrank Field (LinearMap.range (contractionLinear g)) := by
  let ce : Cubic ≃ Cubic := gradedEquiv σ 3
  have hm : contractionMatrix (rename g σ) =
      (contractionMatrix g).submatrix ce σ := by
    ext s i
    change (if i ∈ s.1 then 0 else g ((insert i s.1).map σ.toEmbedding)) =
      (if σ i ∈ s.1.map σ.toEmbedding then 0 else
        g (insert (σ i) (s.1.map σ.toEmbedding)))
    simp [Finset.map_insert]
  calc
    _ = (contractionMatrix (rename g σ)).rank := (contraction_matrix_rank _).symm
    _ = ((contractionMatrix g).submatrix ce σ).rank := by rw [hm]
    _ = (contractionMatrix g).rank := Matrix.rank_submatrix _ ce σ
    _ = _ := contraction_matrix_rank _


end P07FourForm.Permutation

theorem solution : ∀ (g : P07FourForm.Permutation.Support → ZMod 2) (σ : Equiv.Perm (Fin 8)),
    (P07FourForm.pairing (P07FourForm.Permutation.rename g σ)).rank = (P07FourForm.pairing g).rank ∧
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear
      (P07FourForm.Permutation.rename g σ))) =
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) := by
  intro g σ
  exact ⟨P07FourForm.Permutation.pairing_rename_rank g σ,
    P07FourForm.Permutation.contraction_rename_rank g σ⟩

#print axioms solution
