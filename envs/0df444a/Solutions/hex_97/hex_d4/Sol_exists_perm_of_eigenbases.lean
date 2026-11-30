-- Prove2me | solution 1 for exists_perm_of_eigenbases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:11.359203+00:00
-- url     : https://prove2.me/submissions/fe46ae03-c6dd-4652-a364-a0cc47390dad

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    {n : ℕ} {V : M →ₗ[ℂ] M} (e e' : Module.Basis (Fin n) ℂ M) (z w : Fin n → ℂ)
    (he : ∀ k, V (e k) = z k • e k) (he' : ∀ k, V (e' k) = w k • e' k) :
    ∃ σ : Fin n ≃ Fin n, ∀ k, w (σ k) = z k := by
  classical
  have hroots : ∀ (b : Module.Basis (Fin n) ℂ M) (z : Fin n → ℂ), (∀ k, V (b k) = z k • b k) →
      V.charpoly.roots = Multiset.map z Finset.univ.val := by
    intro b z hb
    have hM : LinearMap.toMatrix b b V = Matrix.diagonal z := by
      ext i j
      rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hf : (fun i => Polynomial.X - Polynomial.C (z i)) =
        (fun a => Polynomial.X - Polynomial.C a) ∘ z := rfl
    rw [← LinearMap.charpoly_toMatrix V b, hM, Matrix.charpoly_diagonal,
      Finset.prod_eq_multiset_prod, hf, ← Multiset.map_map (fun a => Polynomial.X - Polynomial.C a) z,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hm := (hroots e z he).symm.trans (hroots e' w he')
  have h1 : ∀ (c : ℂ) (f : Fin n → ℂ), Fintype.card {a // f a = c} =
      (Multiset.filter (fun a => c = f a) Finset.univ.val).card := fun c f => by
    rw [Fintype.card_subtype]; simp_rw [eq_comm (b := c)]; rfl
  have hcard : ∀ c, Fintype.card {a // z a = c} = Fintype.card {b // w b = c} := by
    intro c
    have := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [h1, h1, this]
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hcard c)),
    fun k => Equiv.ofFiberEquiv_map _ k⟩
