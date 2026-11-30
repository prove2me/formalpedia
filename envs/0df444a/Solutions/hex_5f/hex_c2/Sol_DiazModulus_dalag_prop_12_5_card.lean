-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_5_card
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-29T15:31:13.74981+00:00
-- url     : https://prove2.me/submissions/e60364d7-c45b-4dea-8849-854584d1a1cd

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

/-! # DALAG Proposition 12.5, for a field with more than rank θ elements

Let `T` be a space of linear maps `U → V` over a field `k`, `U` finite-dimensional, let `θ ∈ T` have the largest
rank `r` in `T`, and let `ξ ∈ T`. Then `ξ` maps the kernel of `θ` into the image of `θ`. The field may be infinite,
or finite with more than `r` elements. The printed proof (the `(r + 1)`-minors of `θ + aξ` as polynomials in `a`)
gives this bound once one notes that the coefficient of `a^r` in each `(r + 1)`-minor is a minor of `ξ` itself,
zero because `ξ` has rank at most `r`.

The argument below is that one, with the pencil written `cθ + ξ`, `c ∈ k`. Fix `u` with `θ u = 0` and suppose
`v = ξ u` is not in `Im θ`. Take a basis `b₁, …, b_r` of `Im θ` and `xⱼ` with `θ xⱼ = bⱼ`; in `V / kv` the images of
the `bⱼ` stay free. A relation among the images of `c bⱼ + ξ xⱼ` is a kernel vector of `c · 1 + K` for one fixed
`r × r` matrix `K`, and `det (c · 1 + K)` is monic of degree `r` in `c`, so it is non-zero at some `c ∈ k`. For that
`c` the `r + 1` vectors `v = (cθ + ξ) u` and `(cθ + ξ) xⱼ` are free, so `cθ + ξ ∈ T` has rank at least `r + 1`,
against the choice of `θ`. -/

namespace RC11_P12_5c
open DiazModulus Matrix

variable {F : Type*} [Field F]

/-- `det (b • 1 + K) ≠ 0` for some `b` when `F` has more than `m` elements:
`b ↦ det (b • 1 + K)` is the characteristic polynomial of `-K`, monic of degree `m`. -/
theorem exists_det_smul_one_add_ne_zero {m : ℕ} (K : Matrix (Fin m) (Fin m) F)
    (hF : (m : Cardinal) < Cardinal.mk F) :
    ∃ b : F, (b • (1 : Matrix (Fin m) (Fin m) F) + K).det ≠ 0 := by
  obtain ⟨b, hb⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (-K).charpoly
    (Matrix.charpoly_monic _).ne_zero
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hF)
  refine ⟨b, ?_⟩
  rwa [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] at hb

/-- Perturbing an independent family: if `F` has more than `m` elements, `b • f + g` is
linearly independent for some `b`. -/
theorem exists_linearIndependent_smul_add {V : Type*} [AddCommGroup V] [Module F V] {m : ℕ}
    (f g : Fin m → V) (hf : LinearIndependent F f) (hF : (m : Cardinal) < Cardinal.mk F) :
    ∃ b : F, LinearIndependent F (fun i => b • f i + g i) := by
  classical
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F f)
    (LinearMap.ker_eq_bot.2 hf.fintypeLinearCombination_injective)
  set K := LinearMap.toMatrix' (P ∘ₗ Fintype.linearCombination F g)
  obtain ⟨b, hdet⟩ := exists_det_smul_one_add_ne_zero K hF
  refine ⟨b, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩
  have hc' : (b • (1 : Matrix (Fin m) (Fin m) F) + K) *ᵥ c = 0 := by
    have h1 : b • Fintype.linearCombination F f c + Fintype.linearCombination F g c = 0 := by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Finset.smul_sum,
        ← Finset.sum_add_distrib, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_add, smul_comm]
    have h2 := congrArg P h1
    rw [map_add, map_smul, ← LinearMap.comp_apply P, hP, LinearMap.id_apply, map_zero] at h2
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
    exact h2
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hc')

/-- Prop. 12.5 pointwise, with `#F > rank θ` in place of `F` infinite (pencil `c • θ + ξ`). -/
theorem mem_range_of_mem_ker_card {U V : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup V] [Module F V] (T : Submodule F (U →ₗ[F] V))
    {θ : U →ₗ[F] V} (hθ : θ ∈ T)
    (hmax : ∀ φ ∈ T, Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (LinearMap.range θ))
    (hF : (Module.finrank F (LinearMap.range θ) : Cardinal) < Cardinal.mk F)
    {ξ : U →ₗ[F] V} (hξ : ξ ∈ T) {u : U} (hu : θ u = 0) : ξ u ∈ LinearMap.range θ := by
  by_contra hnot
  set W := LinearMap.range θ
  have hv0 : ξ u ≠ 0 := fun h => hnot (h ▸ W.zero_mem)
  let b := Module.finBasisOfFinrankEq F W (rfl : Module.finrank F W = Module.finrank F W)
  choose x hx using fun j => LinearMap.mem_range.1 (b j).2
  set q := (Submodule.span F {ξ u}).mkQ
  have hb : LinearIndependent F (fun j => (b j : V)) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  have hdisj : Disjoint (Submodule.span F (Set.range fun j => (b j : V))) (LinearMap.ker q) := by
    rw [Submodule.ker_mkQ]
    refine Disjoint.mono_left ?_ ((Submodule.disjoint_span_singleton' hv0).2 hnot)
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  obtain ⟨c, hc⟩ := exists_linearIndependent_smul_add (fun j => q (b j : V))
    (fun j => q (ξ (x j))) (hb.map hdisj) hF
  set w : Fin (Module.finrank F W) → V := fun j => c • (b j : V) + ξ (x j) with hw_def
  have hqw : LinearIndependent F (q ∘ w) := by
    have h : q ∘ w = fun j => c • q (b j : V) + q (ξ (x j)) := by
      funext j
      simp [w]
    rw [h]
    exact hc
  have hcons : LinearIndependent F (Fin.cons (ξ u) w : Fin (Module.finrank F W + 1) → V) := by
    refine linearIndependent_finCons.2 ⟨LinearIndependent.of_comp q hqw, fun hmem => hv0 ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
    have hq0 : q (ξ u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
    have h0 : ∑ j, a j • (q ∘ w) j = 0 := by
      simp only [Function.comp_apply, ← map_smul, ← map_sum, ha, hq0]
    have ha0 := Fintype.linearIndependent_iff.1 hqw a h0
    rw [← ha]
    simp [ha0]
  have hspan : Submodule.span F (Set.range (Fin.cons (ξ u) w : Fin (Module.finrank F W + 1) → V)) ≤
      LinearMap.range (c • θ + ξ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_range]
    induction i using Fin.cases with
    | zero => exact ⟨u, by simp [hu]⟩
    | succ j => exact ⟨x j, by simp [w, hx j]⟩
  have hle := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hcons, Fintype.card_fin] at hle
  exact absurd (hle.trans (hmax _ (T.add_mem (T.smul_mem c hθ) hξ))) (Nat.not_succ_le_self _)

end RC11_P12_5c

open DiazModulus RC11_P12_5c in
theorem solution {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] (T : Submodule k (U →ₗ[k] V))
    (θ : U →ₗ[k] V) (hθ : θ ∈ T)
    (hmax : ∀ φ ∈ T, Module.finrank k (LinearMap.range φ) ≤ Module.finrank k (LinearMap.range θ))
    (hk : (Module.finrank k (LinearMap.range θ) : Cardinal) < Cardinal.mk k)
    (ξ : U →ₗ[k] V) (hξ : ξ ∈ T) :
    (LinearMap.ker θ).map ξ ≤ LinearMap.range θ := by
  rintro _ ⟨u, hu, rfl⟩
  exact RC11_P12_5c.mem_range_of_mem_ker_card T hθ hmax hk hξ (LinearMap.mem_ker.1 hu)
