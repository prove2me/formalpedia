-- Prove2me | solution 1 for WeilConjectures.span_top_of_on_range_ker_src_fun
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T02:13:50.520138+00:00
-- url     : https://prove2.me/submissions/4056f7b2-7dae-45a6-b388-28206d20343a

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
    (hker : ∀ i, (∀ j : Fin n, e j ≠ i) →
      f i ∈ LinearMap.ker (Matrix.toLin' M)),
    ⊤ ≤ Submodule.span (Polynomial K) (Set.range f)) := by
  intro H
  have htop : LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ))) = ⊤ := by
    rw [LinearMap.ker_eq_top]; ext x; simp [Matrix.toLin'_apply]
  let b : Module.Basis (Fin 1) (Polynomial ℚ)
      (LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ)))) :=
    ((Pi.basisFun (Polynomial ℚ) (Fin 1)).map (LinearEquiv.ofTop ⊤ rfl).symm).map
      (LinearEquiv.ofEq _ _ htop.symm)
  have hLI := @H ℚ (Fin 1) _ _ _ 0 0 0 (Function.Embedding.ofIsEmpty)
    (Pi.basisFun (Polynomial ℚ) (Fin 1)) (fun j => j.elim0) 1 b (fun _ => 0)
    (fun i => by simp) (fun j => j.elim0) (fun i _ => by simp)
  have hspan : Submodule.span (Polynomial ℚ) (Set.range (fun _ : Fin 1 => (0 : Fin 1 → Polynomial ℚ))) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  rw [hspan] at hLI
  have h1 : (Pi.single 0 1 : Fin 1 → Polynomial ℚ) ∈ (⊥ : Submodule (Polynomial ℚ) (Fin 1 → Polynomial ℚ)) :=
    hLI Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  have := congrFun h1 0
  simp at this
