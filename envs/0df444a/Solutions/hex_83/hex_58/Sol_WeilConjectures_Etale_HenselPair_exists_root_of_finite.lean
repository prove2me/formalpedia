-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_root_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:56.464105+00:00
-- url     : https://prove2.me/submissions/1e9d219e-18a9-40db-b402-fe1c4f5835cd

import Mathlib
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair
import Theorems.hex_39.hex_38.Thm_WeilConjectures_Etale_HenselPair_exists_isIdempotentElem_mk_eq_of_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_root_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

section Root

variable {A : Type u} [CommRing A] [HenselianLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

/-- Hensel's lemma for finite algebras over a henselian local ring -/
theorem _root_.solution (f : B[X]) (hf : f.Monic) (a₀ : B)
    (h₁ : f.eval a₀ ∈ (maximalIdeal A).map (algebraMap A B))
    (h₂ : IsUnit (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))
      (f.derivative.eval a₀))) :
    ∃ a : B, f.IsRoot a ∧ a - a₀ ∈ (maximalIdeal A).map (algebraMap A B) := by
  classical
  set J : Ideal B := (maximalIdeal A).map (algebraMap A B) with hJdef
  have hJ : J ≤ Ideal.jacobson ⊥ := map_maximalIdeal_le_jacobson
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨a₀, Subsingleton.elim _ _, by rw [Subsingleton.elim (a₀ - a₀) 0]; exact J.zero_mem⟩

  set d := f.natDegree with hd_def
  have hd : 1 ≤ d := by
    by_contra hcon
    have h0 : f.natDegree = 0 := by omega
    rw [hf.natDegree_eq_zero.mp h0, eval_one] at h₁
    have := (Ideal.mem_jacobson_bot.mp (hJ h₁)) (-1)
    rw [one_mul, neg_add_cancel] at this
    exact not_isUnit_zero this

  obtain ⟨g, hg⟩ : ∃ g, g = f /ₘ (X - C a₀) := ⟨_, rfl⟩
  set c := f.eval a₀ with hc
  have hfg : f = (X - C a₀) * g + C c := by
    have := modByMonic_add_div f (X - C a₀)
    rw [modByMonic_X_sub_C_eq_C_eval, ← hg] at this
    rw [← this, add_comm]
  have hgdeg : g.natDegree = d - 1 := by
    rw [hg, natDegree_divByMonic f (monic_X_sub_C a₀), natDegree_X_sub_C]
  have hgcoeff : g.coeff (d - 1) = 1 := by
    have h := congrArg (fun p ↦ p.coeff d) hfg
    have hlead : f.coeff d = 1 := hf
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hz : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hk, coeff_add, mul_comm, coeff_mul_X_sub_C, coeff_C, if_neg (by omega), hz, zero_mul,
      sub_zero, add_zero, ← hk, hlead] at h
    rw [hk, Nat.add_sub_cancel]
    exact h.symm
  have hgdeg' : g.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero]
    refine (degree_le_natDegree).trans_lt ?_
    rw [hgdeg]; exact_mod_cast (by omega : d - 1 < d)
  have hderiv : f.derivative.eval a₀ = g.eval a₀ := by
    rw [hfg]
    simp [derivative_mul]

  obtain ⟨w', hw'⟩ := h₂.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w'
  have hv : g.eval a₀ * v - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, map_mul, map_one, ← hderiv]; exact hw'

  let D := AdjoinRoot f
  let T : D := AdjoinRoot.root f
  let ι := algebraMap B D
  have : Module.Finite B D := (AdjoinRoot.powerBasis' hf).finite
  have : Module.Finite A D := Module.Finite.trans B D
  set JC : Ideal D := (maximalIdeal A).map (algebraMap A D) with hJCdef
  have hJC : JC = J.map ι := by
    rw [hJCdef, hJdef, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hmemι : ∀ {β : B}, β ∈ J → ι β ∈ JC := fun h ↦ hJC ▸ Ideal.mem_map_of_mem ι h
  let mk : B[X] →ₐ[B] D := aeval T
  have hfT : mk f = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmkX : mk X = T := aeval_X T
  have hmkC : ∀ β, mk (C β) = ι β := fun β ↦ by simp [mk, ι]
  set G := mk g with hG
  have hTG : (T - ι a₀) * G = - ι c := by
    have h := congrArg mk hfg
    rw [hfT, map_add, map_mul, map_sub, hmkX, hmkC, hmkC] at h
    linear_combination h.symm
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := a₀) (p := g)
  have hGh : G = ι (g.eval a₀) + (T - ι a₀) * mk h := by
    have h' := congrArg mk hh
    rw [map_sub, map_mul, map_sub, hmkX, hmkC, hmkC] at h'
    linear_combination h'

  have hidem : IsIdempotentElem (Ideal.Quotient.mk JC (ι v * G)) := by
    change _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]
    have heq : ι v * G * (ι v * G) - ι v * G =
        ι (v * (g.eval a₀ * v - 1)) * G - ι (v * v * c) * mk h := by
      simp only [map_mul, map_sub, map_one]
      have h3 : G * G = ι (g.eval a₀) * G - ι c * mk h := by
        linear_combination G * hGh + mk h * hTG
      linear_combination ι v * ι v * h3
    rw [heq]
    exact JC.sub_mem (JC.mul_mem_right _ (hmemι (J.mul_mem_left _ hv)))
      (JC.mul_mem_right _ (hmemι (J.mul_mem_left _ h₁)))
  obtain ⟨e, he, hemk⟩ := exists_isIdempotentElem_mk_eq_of_finite (A := A) JC hidem
  have he' : e - ι v * G ∈ JC := Ideal.Quotient.eq.mp hemk
  have hwJ : e * (T - ι a₀) ∈ JC := by
    have : e * (T - ι a₀) = (e - ι v * G) * (T - ι a₀) - ι (v * c) := by
      rw [map_mul]; linear_combination (ι v) * hTG
    rw [this]
    exact JC.sub_mem (JC.mul_mem_right _ he') (hmemι (J.mul_mem_left _ h₁))

  have hJCsmul : ∀ x ∈ JC, x ∈ J • (⊤ : Submodule B D) := by
    intro x hx
    rw [Ideal.smul_top_eq_map]
    rw [hJC] at hx
    exact hx

  let μ : D →ₗ[B] D := LinearMap.mulLeft B e
  let P : Submodule B D := (⊤ : Submodule B D).map μ
  let N : Submodule B D := Submodule.span B {e}
  have hPfg : P.FG := (Module.Finite.fg_top).map μ
  have hPN : P ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hPfg hJ ?_
    rintro y ⟨z, -, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    change μ (mk p) ∈ _
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a₀) (p := p)
    have hp : mk p = ι (p.eval a₀) + mk q * (T - ι a₀) := by
      have h' := congrArg mk hq
      rw [map_sub, map_mul, map_sub, hmkX, hmkC, hmkC] at h'
      linear_combination h'
    have hy : μ (mk p) = (p.eval a₀) • e + μ (mk q * (e * (T - ι a₀))) := by
      simp only [μ, LinearMap.mulLeft_apply, hp, Algebra.smul_def]
      have : e * e = e := he
      linear_combination (-(mk q * (T - ι a₀))) * this
    rw [hy]
    refine Submodule.add_mem_sup (N.smul_mem _ (Submodule.mem_span_singleton_self e)) ?_
    rw [← Submodule.map_smul'' J (⊤ : Submodule B D) μ]
    exact Submodule.mem_map_of_mem (hJCsmul _ (JC.mul_mem_left _ hwJ))

  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hPN ⟨T, trivial, rfl⟩)
  change b • e = e * T at hb

  let lam : D →ₗ[B] B := (lcoeff B (d - 1)).comp (AdjoinRoot.modByMonicHom hf)
  have hlamJ : ∀ x ∈ JC, lam x ∈ J := by
    intro x hx
    refine Submodule.smul_induction_on (hJCsmul x hx) (fun r hr y _ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact J.add_mem h₁ h₂)
    rw [map_smul, smul_eq_mul]; exact J.mul_mem_right _ hr
  have hlamG : ∀ β, lam (ι β * G) = β := by
    intro β
    have : ι β * G = AdjoinRoot.mk f (C β * g) := by
      rw [← AdjoinRoot.aeval_eq, map_mul]
      change ι β * G = mk (C β) * mk g
      rw [hmkC]
    have hdeg : (C β * g).degree < f.degree := by
      rw [← smul_eq_C_mul]; exact (degree_smul_le β g).trans_lt hgdeg'
    change lcoeff B (d - 1) (AdjoinRoot.modByMonicHom hf (ι β * G)) = β
    rw [this, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr hdeg]
    simp [coeff_C_mul, hgcoeff]

  have hL : ∀ β : B, ι β * e ∈ JC → β ∈ J := by
    intro β hβ
    have h1 : ι (β * v) * G ∈ JC := by
      have : ι (β * v) * G = ι β * e - ι β * (e - ι v * G) := by rw [map_mul]; ring
      rw [this]; exact JC.sub_mem hβ (JC.mul_mem_left _ he')
    have h2 : β * v ∈ J := by
      have := hlamJ _ h1
      rwa [hlamG] at this
    have : β = (β * v) * g.eval a₀ - β * (g.eval a₀ * v - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right _ h2) (J.mul_mem_left _ hv)

  let bas := (AdjoinRoot.powerBasis' hf).basis
  have hβ : ∀ j, ∃ β : B, β • e = e * bas j := fun j ↦
    Submodule.mem_span_singleton.mp (hPN ⟨bas j, trivial, rfl⟩)
  choose β hβ using hβ
  let s : D →ₗ[B] B := bas.constr B β
  have hs : ∀ x, s x • e = e * x := by
    have : LinearMap.smulRight s e = μ := bas.ext fun j ↦ by
      simp only [LinearMap.smulRight_apply, s, Module.Basis.constr_basis, hβ, μ,
        LinearMap.mulLeft_apply]
    intro x
    exact congrArg (fun φ : D →ₗ[B] D ↦ φ x) this

  have hK : ∀ β : B, β • e = 0 → β = 0 := by
    have hu : (1 - s e) • e = 0 := by rw [sub_smul, one_smul, hs, he.eq, sub_self]
    have hβu : ∀ β : B, β • e = 0 → β = β * (1 - s e) := by
      intro β h0
      have : β * s e = 0 := by rw [← smul_eq_mul, ← map_smul, h0, map_zero]
      rw [mul_sub, mul_one, this, sub_zero]
    have huJ : 1 - s e ∈ J := hL _ (by rw [← Algebra.smul_def, hu]; exact JC.zero_mem)
    have hu0 : 1 - s e = 0 := by
      refine eq_of_isIdempotentElem_of_mk_eq hJ ?_ IsIdempotentElem.zero ?_
      · exact (hβu _ hu).symm
      · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact huJ
    intro β h0
    rw [hβu β h0, hu0, mul_zero]

  have hTb : e * (T - ι b) = 0 := by
    rw [mul_sub, ← hb, Algebra.smul_def, mul_comm]; exact sub_self _
  have hfb : (f.eval b) • e = 0 := by
    obtain ⟨r, hr⟩ := sub_dvd_eval_sub T (ι b) (f.map ι)
    rw [eval_map_algebraMap, eval_map_algebraMap, show aeval T f = 0 from hfT,
      aeval_algebraMap_apply_eq_algebraMap_eval, zero_sub] at hr
    rw [Algebra.smul_def]
    have : e * (ι (f.eval b)) = - (e * (T - ι b)) * r := by
      change e * algebraMap B D (f.eval b) = _
      rw [neg_mul, mul_assoc, ← hr]; ring
    rw [mul_comm, this, hTb, neg_zero, zero_mul]
  refine ⟨b, hK _ hfb, hL _ ?_⟩
  have : ι (b - a₀) * e = e * (T - ι a₀) := by
    rw [map_sub, sub_mul, ← Algebra.smul_def, hb]; ring
  rw [this]; exact hwJ

end Root

end WeilConjectures.Etale.HenselPair
end

end
