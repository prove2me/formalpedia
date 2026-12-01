-- Prove2me | solution 1 for WeilConjectures.linearIndependent_of_bKer_indexed_src_fun
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T02:06:47.703992+00:00
-- url     : https://prove2.me/submissions/cd4d5ded-d7b7-4592-9d67-4316fa0bdeca

import Mathlib

theorem solution : ¬ (∀
    {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial K))
    (d : ι → Polynomial K)
    {n : ℕ} (e : Fin n ↪ ι)
    (bTgt : Module.Basis ι (Polynomial K) (ι → Polynomial K))
    (v : Fin n → (ι → Polynomial K))
    {m : ℕ}
    (bKer : Module.Basis (Fin m) (Polynomial K)
      (LinearMap.ker (Matrix.toLin' M)))
    (f : ι → (ι → Polynomial K))
    (hmap : ∀ i, Matrix.toLin' M (f i) = d i • bTgt i)
    (hon : ∀ j, f (e j) = v j)
    (σ : {i : ι // ∀ j : Fin n, e j ≠ i} ≃ Fin m)
    (hσ : ∀ i (h : ∀ j : Fin n, e j ≠ i),
      f i = (bKer (σ ⟨i, h⟩) : ι → Polynomial K)),
    LinearIndependent (Polynomial K) f) := by
  intro H
  haveI hsub : Subsingleton (LinearMap.ker (Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ)))) := by
    constructor
    intro a b
    apply Subtype.ext
    have ha : (a : Fin 1 → Polynomial ℚ) = 0 := by
      simpa [Matrix.toLin'_apply] using (LinearMap.mem_ker.mp a.2)
    have hb : (b : Fin 1 → Polynomial ℚ) = 0 := by
      simpa [Matrix.toLin'_apply] using (LinearMap.mem_ker.mp b.2)
    rw [ha, hb]
  let b : Module.Basis (Fin 0) (Polynomial ℚ)
      (LinearMap.ker (Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ)))) :=
    Module.Basis.empty _
  haveI : IsEmpty {i : Fin 1 // ∀ j : Fin 1, (Function.Embedding.refl (Fin 1)) j ≠ i} :=
    ⟨fun ⟨i, hi⟩ => hi i rfl⟩
  have hLI := @H ℚ (Fin 1) _ _ _ 1 0 1 (Function.Embedding.refl (Fin 1))
    (Pi.basisFun (Polynomial ℚ) (Fin 1)) (fun _ => 0) 0 b (fun _ => 0)
    (fun i => by simp) (fun j => rfl) (Equiv.equivOfIsEmpty _ _)
    (fun i h => absurd rfl (h i))
  exact hLI.ne_zero 0 rfl
