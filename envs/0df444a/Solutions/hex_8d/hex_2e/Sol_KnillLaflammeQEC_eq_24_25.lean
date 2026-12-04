-- Prove2me | solution 1 for KnillLaflammeQEC.eq_24_25
-- status  : ACCEPTED   (prove)
-- author  : @utkuokur
-- created : 2026-12-04T19:00:03.210635+00:00
-- url     : https://prove2.me/submissions/9b5cc61f-f117-40b0-8a29-1713476a6375

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate

namespace KnillLaflammeQEC.Aux2425

variable {ι : Type*} [Fintype ι]

theorem act_add (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x + y) = act M x + act M y := by
  simp [act, Matrix.mulVec_add]

theorem act_smul (M : Matrix ι ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    act M (c • x) = c • act M x := by
  simp [act, Matrix.mulVec_smul]

theorem add_act (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M + N) x = act M x + act N x := by
  simp [act, Matrix.add_mulVec]

theorem sub_act (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M - N) x = act M x - act N x := by
  simp [act, Matrix.sub_mulVec]

theorem zero_act (x : EuclideanSpace ℂ ι) : act (0 : Matrix ι ι ℂ) x = 0 := by
  simp [act]

theorem act_mul (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M * N) x = act M (act N x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem one_act [DecidableEq ι] (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  simp [act]

theorem sum_act {K : Type*} (s : Finset K) (M : K → Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (∑ k ∈ s, M k) x = ∑ k ∈ s, act (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_act]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_act, ih]

/-- The action of a matrix as a linear map. -/
noncomputable def actL (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun := act M
  map_add' := act_add M
  map_smul' := act_smul M

theorem actL_apply (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : actL M x = act M x := rfl

/-- The conjugate transpose is the adjoint. -/
theorem inner_act_left (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  classical
  have h1 : ∀ (N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι),
      act N z = Matrix.toEuclideanLin N z := fun N z => rfl
  rw [h1, h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- The rank-one operator `|x⟩⟨x|` maps `y` to `⟨x|y⟩ x`. -/
theorem act_vecMulVec (x y : EuclideanSpace ℂ ι) :
    act (Matrix.vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp x))) y = inner ℂ x y • x := by
  ext k
  simp only [act, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A unitary matrix preserves inner products. -/
theorem inner_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act (U : Matrix ι ι ℂ) x) (act (U : Matrix ι ι ℂ) y) = inner ℂ x y := by
  have h : ((U : Matrix ι ι ℂ))ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    have h' := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using h'
  rw [inner_act_left, ← act_mul, h, one_act]

/-- Orthogonality of the generators extends to the spans. -/
theorem inner_span_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : E →ₗ[ℂ] E) (s t : Set E)
    (h : ∀ x ∈ s, ∀ y ∈ t, inner ℂ (f x) (g y) = 0) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ t, inner ℂ (f x) (g y) = 0 := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, inner_smul_right, hy, mul_zero]
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, inner_add_left, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]

/-- The vectors `|ν^i_r⟩ = U_i |ν⁰_r⟩` form an orthonormal family. -/
theorem ortho_family [DecidableEq ι] {κ ρ α : Type*} [DecidableEq κ] [DecidableEq ρ]
    (A : α → Matrix ι ι ℂ) (e : κ → EuclideanSpace ℂ ι) (i₀ : κ)
    (U : κ → Matrix.unitaryGroup ι ℂ)
    (hU : ∀ (i : κ) (a : α),
      act (U i : Matrix ι ι ℂ) (act (A a) (e i₀)) = act (A a) (e i))
    (ν₀ : ρ → EuclideanSpace ℂ ι) (hν₀ : Orthonormal ℂ ν₀)
    (hν₀span : Submodule.span ℂ (Set.range ν₀) =
      Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)))
    (h20 : ∀ i j : κ, i ≠ j → ∀ a b : α,
      inner ℂ (e i) (act ((A a)ᴴ * A b) (e j)) = 0) :
    ∀ (i : κ) (r : ρ) (j : κ) (s : ρ),
      inner ℂ (act (U i : Matrix ι ι ℂ) (ν₀ r)) (act (U j : Matrix ι ι ℂ) (ν₀ s)) =
        if i = j ∧ r = s then (1 : ℂ) else 0 := by
  intro i r j s
  by_cases hij : i = j
  · subst hij
    rw [inner_unitary, orthonormal_iff_ite.mp hν₀ r s]
    simp
  · have hz := inner_span_zero (actL (U i : Matrix ι ι ℂ)) (actL (U j : Matrix ι ι ℂ))
      (Set.range fun a => act (A a) (e i₀)) (Set.range fun a => act (A a) (e i₀)) (by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        rw [actL_apply, actL_apply, hU i a, hU j b, inner_act_left, ← act_mul]
        exact h20 i j hij a b)
    have hr : ν₀ r ∈ Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) := by
      rw [← hν₀span]; exact Submodule.subset_span ⟨r, rfl⟩
    have hs : ν₀ s ∈ Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) := by
      rw [← hν₀span]; exact Submodule.subset_span ⟨s, rfl⟩
    have h0 := hz _ hr _ hs
    rw [actL_apply, actL_apply] at h0
    rw [h0, if_neg (fun h => hij h.1)]

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]

/-- The projection `Σ_i |ν^i_r⟩⟨ν^i_r|` picks the `r`-th coefficient. -/
theorem proj_apply (ν : κ → ρ → EuclideanSpace ℂ ι)
    (horth : ∀ i r j s, inner ℂ (ν i r) (ν j s) = if i = j ∧ r = s then (1 : ℂ) else 0)
    (β : ρ → ℂ) (j : κ) (r : ρ) :
    act (∑ i, Matrix.vecMulVec (WithLp.ofLp (ν i r)) (star (WithLp.ofLp (ν i r))))
      (∑ s, β s • ν j s) = β r • ν j r := by
  rw [sum_act]
  simp only [act_vecMulVec, inner_sum, inner_smul_right, horth]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- The complementary projection annihilates the span of the `|ν^i_r⟩`. -/
theorem compl_apply [DecidableEq ι] (ν : κ → ρ → EuclideanSpace ℂ ι)
    (horth : ∀ i r j s, inner ℂ (ν i r) (ν j s) = if i = j ∧ r = s then (1 : ℂ) else 0)
    (β : ρ → ℂ) (j : κ) :
    act (1 - ∑ i, ∑ r, Matrix.vecMulVec (WithLp.ofLp (ν i r)) (star (WithLp.ofLp (ν i r))))
      (∑ s, β s • ν j s) = 0 := by
  rw [sub_act, one_act, sum_act]
  simp only [sum_act, act_vecMulVec, inner_sum, inner_smul_right, horth]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

end KnillLaflammeQEC.Aux2425

open KnillLaflammeQEC.Aux2425 in
theorem solution {ι κ ρ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ]
    (C : Submodule ℂ (EuclideanSpace ℂ ι)) (A : α → Matrix ι ι ℂ)
    (e : κ → EuclideanSpace ℂ ι) (he : Orthonormal ℂ e)
    (hspan : Submodule.span ℂ (Set.range e) = C) (i₀ : κ)
    (U : κ → Matrix.unitaryGroup ι ℂ)
    (hU : ∀ (i : κ) (a : α),
      QAlgorithms.act (U i : Matrix ι ι ℂ) (QAlgorithms.act (A a) (e i₀)) =
        QAlgorithms.act (A a) (e i))
    (ν₀ : ρ → EuclideanSpace ℂ ι) (hν₀ : Orthonormal ℂ ν₀)
    (hν₀span : Submodule.span ℂ (Set.range ν₀) =
      Submodule.span ℂ (Set.range fun a => QAlgorithms.act (A a) (e i₀)))
    (h20 : ∀ i j : κ, i ≠ j → ∀ a b : α,
      inner ℂ (e i) (QAlgorithms.act ((A a)ᴴ * A b) (e j)) = 0)
    (V : ρ → Matrix.unitaryGroup ι ℂ)
    (hV : ∀ (i : κ) (r : ρ),
      QAlgorithms.act (V r : Matrix ι ι ℂ) (QAlgorithms.act (U i : Matrix ι ι ℂ) (ν₀ r)) = e i)
    (Rr : ρ → Matrix ι ι ℂ)
    (hRr : ∀ r, Rr r = (V r : Matrix ι ι ℂ) * ∑ i, Matrix.vecMulVec
      (WithLp.ofLp (QAlgorithms.act (U i : Matrix ι ι ℂ) (ν₀ r)))
      (star (WithLp.ofLp (QAlgorithms.act (U i : Matrix ι ι ℂ) (ν₀ r)))))
    (O : Matrix ι ι ℂ)
    (hO : O = 1 - ∑ i, ∑ r, Matrix.vecMulVec
      (WithLp.ofLp (QAlgorithms.act (U i : Matrix ι ι ℂ) (ν₀ r)))
      (star (WithLp.ofLp (QAlgorithms.act (U i : Matrix ι ι ℂ) (ν₀ r))))) :
    (∀ (a : α) (r : ρ), ∀ ψ ∈ C,
      QAlgorithms.act (Rr r * A a) ψ = inner ℂ (ν₀ r) (QAlgorithms.act (A a) (e i₀)) • ψ) ∧
      (∀ a : α, ∀ ψ ∈ C, QAlgorithms.act (O * A a) ψ = 0) := by
  classical
  -- the coefficients `β⁰_ar`
  obtain ⟨β, hβ⟩ : ∃ β : α → ρ → ℂ, ∀ a r, β a r = inner ℂ (ν₀ r) (act (A a) (e i₀)) :=
    ⟨_, fun _ _ => rfl⟩
  -- expansion of `A_a |0_L⟩` in the basis `ν⁰`
  have hexp0 : ∀ a, act (A a) (e i₀) = ∑ r, β a r • ν₀ r := by
    intro a
    have hmem : act (A a) (e i₀) ∈ Submodule.span ℂ (Set.range ν₀) := by
      rw [hν₀span]; exact Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have hcβ : ∀ r, β a r = c r := by
      intro r
      rw [hβ, ← hc, hν₀.inner_right_fintype]
    rw [← hc]
    exact Finset.sum_congr rfl fun r _ => by rw [hcβ]
  -- expansion of `A_a |i_L⟩` in the basis `ν^i`
  have hexp : ∀ a i, act (A a) (e i) = ∑ r, β a r • act (U i : Matrix ι ι ℂ) (ν₀ r) := by
    intro a i
    rw [← hU i a, hexp0 a, ← actL_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, actL_apply]
  have horth := ortho_family A e i₀ U hU ν₀ hν₀ hν₀span h20
  -- the two identities on the basis vectors of the code
  have hb1 : ∀ a r j, act (Rr r * A a) (e j) = β a r • e j := by
    intro a r j
    have hp := proj_apply (fun i r => act (U i : Matrix ι ι ℂ) (ν₀ r)) horth (β a) j r
    beta_reduce at hp
    rw [hRr r, Matrix.mul_assoc, act_mul, act_mul, hexp a j, hp, act_smul, hV j r]
  have hb2 : ∀ a j, act (O * A a) (e j) = 0 := by
    intro a j
    have hp := compl_apply (fun i r => act (U i : Matrix ι ι ℂ) (ν₀ r)) horth (β a) j
    beta_reduce at hp
    rw [hO, act_mul, hexp a j, hp]
  -- extension to the code by linearity
  refine ⟨fun a r ψ hψ => ?_, fun a ψ hψ => ?_⟩
  · rw [← hspan] at hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hb1 a r j, hβ]
    | zero => simp [act]
    | add x y _ _ hx hy => rw [act_add, hx, hy, smul_add]
    | smul c x _ hx => rw [act_smul, hx, smul_comm]
  · rw [← hspan] at hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hb2 a j
    | zero => simp [act]
    | add x y _ _ hx hy => rw [act_add, hx, hy, add_zero]
    | smul c x _ hx => rw [act_smul, hx, smul_zero]
