-- Prove2me | solution 1 for SymBreakQGT.lemma_J_11
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:02:10.233571+00:00
-- url     : https://prove2.me/submissions/0278d804-cf72-4f49-9cc8-a13d29e9474b

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open scoped InnerProductSpace
namespace InvariantBlocks

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] (𝓜 : Set (W →ₗ[ℂ] W))

def Stable (S : Submodule ℂ W) := ∀ A ∈ 𝓜, ∀ v ∈ S, A v ∈ S

def Irreducible (S : Submodule ℂ W) :=
  S ≠ ⊥ ∧ Stable 𝓜 S ∧
    ∀ T : Submodule ℂ W, T ≤ S → Stable 𝓜 T → T = ⊥ ∨ T = S

theorem stablePerp (h𝓜 : ∀ A ∈ 𝓜, LinearMap.adjoint A = A ∨ LinearMap.adjoint A = -A)
    {S : Submodule ℂ W} (hs : Stable 𝓜 S) : Stable 𝓜 Sᗮ := by
  intro A ha x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← LinearMap.adjoint_inner_left]
  apply (S.mem_orthogonal x).mp hx
  rcases h𝓜 A ha with h|h
  · rw [h]
    exact hs A ha y hy
  · rw [h, LinearMap.neg_apply]
    exact S.neg_mem (hs A ha y hy)

theorem splitAll (h𝓜 : ∀ A ∈ 𝓜, LinearMap.adjoint A = A ∨ LinearMap.adjoint A = -A)
    (S : Submodule ℂ W) (hs : Stable 𝓜 S) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Submodule ℂ W),
      (∀ i j, i ≠ j → U i ⟂ U j) ∧ (⨆ i, U i) = S ∧ ∀ i, Irreducible 𝓜 (U i) := by
  induction S using (measure fun T : Submodule ℂ W => Module.finrank ℂ T).wf.induction with
  | h S ih =>
    by_cases h0 : S = ⊥
    · refine ⟨Empty, inferInstance, fun _ => ⊥, (fun i => nomatch i), ?_, (fun i => nomatch i)⟩
      simp [h0]
    by_cases hir : ∀ T : Submodule ℂ W, T ≤ S → Stable 𝓜 T → T = ⊥ ∨ T = S
    · exact ⟨Unit, inferInstance, fun _ => S, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
        by simp, fun _ => ⟨h0, hs, hir⟩⟩
    push Not at hir
    obtain ⟨T, ht, hT, ht0, hne⟩ := hir
    let R := Tᗮ ⊓ S
    have hR : Stable 𝓜 R := fun A ha x hx =>
      ⟨stablePerp 𝓜 h𝓜 hT A ha x hx.1, hs A ha x hx.2⟩
    have hr : R < S := by
      apply lt_of_le_of_ne inf_le_right
      intro eq
      have hle : T ≤ Tᗮ := ht.trans (eq ▸ (show R ≤ Tᗮ from inf_le_left))
      exact ht0 ((inf_eq_left.mpr hle).symm.trans T.inf_orthogonal_eq_bot)
    have hsup : T ⊔ R = S := by
      rw [show R = Tᗮ ⊓ S from rfl, ← sup_inf_assoc_of_le _ ht,
        Submodule.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq]
    obtain ⟨α, fα, U, hu, su, iu⟩ :=
      ih T (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ht hne)) hT
    obtain ⟨β, fβ, V, hv, sv, iv⟩ :=
      ih R (Submodule.finrank_lt_finrank_of_lt hr) hR
    have cross (i : α) (j : β) : V j ⟂ U i := by
      have hi : U i ≤ T := su ▸ le_iSup U i
      have hj : V j ≤ R := sv ▸ le_iSup V j
      exact Submodule.isOrtho_iff_le.mpr
        ((hj.trans inf_le_left).trans (Submodule.orthogonal_le hi))
    refine ⟨α ⊕ β, inferInstance, Sum.elim U V, ?_, ?_, ?_⟩
    · rintro (i|i) (j|j) hij
      · exact hu i j (fun h => hij (congrArg Sum.inl h))
      · exact (cross i j).symm
      · exact cross j i
      · exact hv i j (fun h => hij (congrArg Sum.inr h))
    · rw [iSup_sum]
      exact (congrArg₂ (· ⊔ ·) su sv).trans hsup
    · rintro (i|i)
      · exact iu i
      · exact iv i

end InvariantBlocks

theorem solution {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (𝓜 : Set (W →ₗ[ℂ] W))
    (h𝓜 : ∀ A ∈ 𝓜, LinearMap.adjoint A = A ∨ LinearMap.adjoint A = -A) :
    ∃ (κ : Type) (_ : Fintype κ) (Wm : κ → Submodule ℂ W),
      (∀ i j, i ≠ j → Wm i ⟂ Wm j) ∧ (⨆ i, Wm i) = ⊤ ∧
      ∀ i, Wm i ≠ ⊥ ∧ (∀ A ∈ 𝓜, ∀ v ∈ Wm i, A v ∈ Wm i) ∧
        ∀ S : Submodule ℂ W, S ≤ Wm i → (∀ A ∈ 𝓜, ∀ v ∈ S, A v ∈ S) → S = ⊥ ∨ S = Wm i := by
  exact InvariantBlocks.splitAll 𝓜 h𝓜 ⊤ (fun _ _ _ _ => Submodule.mem_top)
