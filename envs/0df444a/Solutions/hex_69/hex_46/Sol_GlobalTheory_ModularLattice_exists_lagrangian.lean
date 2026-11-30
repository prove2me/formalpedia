-- Prove2me | solution 1 for GlobalTheory.ModularLattice.exists_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:26.23629+00:00
-- url     : https://prove2.me/submissions/1c65e3c6-ca61-4ec0-83a8-969525cbe672

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {k : Type} [Field k] (τ : k →+* k) {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
namespace GlobalTheory.ModularLattice
theorem _root_.solution (hτ : ∀ x, τ (τ x) = x) (hN : ∀ z, τ z = z → ∃ a, a * τ a = z)
    (hev : Even (finrank k V)) (f : V → V → k) (hadd : ∀ y x x', f y (x + x') = f y x + f y x')
    (hsm : ∀ y (a : k) x, f y (a • x) = a * f y x) (hsy : ∀ x y, f y x = τ (f x y))
    (hnd : ∀ x, (∀ y, f y x = 0) → x = 0) : ∃ U : Submodule k V, ∀ x, x ∈ U ↔ ∀ y ∈ U, f y x = 0 := by
  classical
  let φ : V → V →ₗ[k] k := fun y => { toFun := f y, map_add' := hadd y, map_smul' := hsm y }
  have hφ : ∀ y x, φ y x = f y x := fun _ _ => rfl
  have hadd' : ∀ y y' x, f (y + y') x = f y x + f y' x := by
    intro y y' x; rw [hsy x (y + y'), hadd, map_add, ← hsy, ← hsy]
  have hsm' : ∀ (a : k) y x, f (a • y) x = τ a * f y x := by
    intro a y x; rw [hsy x (a • y), hsm, map_mul, ← hsy]
  have hz : ∀ x y, f x y = 0 → f y x = 0 := fun x y h => by rw [hsy, h, map_zero]
  obtain ⟨U, hU, hmax⟩ := (set_has_maximal_iff_noetherian (R := k) (M := V)).2 inferInstance
    {U | ∀ x ∈ U, ∀ y ∈ U, f y x = 0} ⟨⊥, fun x hx y _ => by
      rw [(Submodule.mem_bot k).1 hx]; exact (φ y).map_zero⟩
  let P : Submodule k V := ⨅ y : U, LinearMap.ker (φ y)
  have hP : ∀ x, x ∈ P ↔ ∀ y ∈ U, f y x = 0 := by
    intro x; simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, hφ, Subtype.forall]
  have hUP : U ≤ P := fun x hx => (hP x).2 (hU x hx)
  have hiso : ∀ x ∈ P, f x x = 0 → x ∈ U := by
    intro x hx hxx
    by_contra hxU
    refine hmax (U ⊔ k ∙ x) ?_ (lt_of_le_of_ne le_sup_left fun h => hxU ?_)
    · intro a ha b hb
      obtain ⟨u, hu, a', ha', rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨u', hu', b', hb', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha'
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb'
      rw [hadd, hadd', hadd', hsm, hsm, hsm', hsm', hU u hu u' hu', (hP x).1 hx u' hu',
        hz _ _ ((hP x).1 hx u hu), hxx]
      ring
    · rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

  have hdim : finrank k P + finrank k U = finrank k V := by
    let b := Module.finBasis k U
    let ψ : V →ₗ[k] (Fin (finrank k U) → k) := LinearMap.pi fun i => φ (b i)
    have hker : LinearMap.ker ψ = P := by
      ext x
      rw [hP, LinearMap.mem_ker]
      constructor
      · intro h y hy
        have h1 : ∀ i, f (b i) x = 0 := fun i => congrFun h i
        have h2 : ∀ z ∈ Submodule.span k (Set.range b), f (z : U) x = 0 := by
          intro z hz'
          induction hz' using Submodule.span_induction with
          | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h1 i
          | zero => exact hz _ _ (φ x).map_zero
          | add z w _ _ h1 h2 => rw [Submodule.coe_add, hadd', h1, h2, add_zero]
          | smul a z _ h1 => rw [Submodule.coe_smul, hsm', h1, mul_zero]
        exact h2 ⟨y, hy⟩ (b.mem_span _)
      · intro h; funext i; exact h _ (b i).2
    have hrange : LinearMap.range ψ = ⊤ := by
      by_contra hne
      obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      apply hg0
      let a : Fin (finrank k U) → k := fun i => g (Pi.single i 1)
      have hga : ∀ v, g v = ∑ i, v i * a i := by
        intro v
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
      have h0 : ((∑ i, τ (a i) • b i : U) : V) = 0 := by
        apply hnd
        intro y
        have h1 : g (ψ y) = 0 := hg ⟨y, rfl⟩
        rw [hga] at h1
        rw [← hφ, Submodule.coe_sum, map_sum]
        have h2 := congrArg τ h1
        rw [map_sum, map_zero] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.coe_smul, hφ, hsm, map_mul, hsy (b i) y, mul_comm]; rfl
      have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext h0)
      have h2 : ∀ i, a i = 0 := fun i => by rw [← hτ (a i), h1 i, map_zero]
      ext v
      simp [hga, h2]
    have := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker, hrange, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨U, fun x => ⟨fun hx => hU x hx, fun hx => ?_⟩⟩
  by_contra hxU
  have hxP := (hP x).2 hx
  have hxx : f x x ≠ 0 := fun h => hxU (hiso x hxP h)
  have hPe : P = U ⊔ k ∙ x := by
    refine le_antisymm (fun y hy => ?_) (sup_le hUP ((Submodule.span_singleton_le_iff_mem _ _).2 hxP))
    let y' := y - (f x y / f x x) • x
    have hy'P : y' ∈ P := P.sub_mem hy (P.smul_mem _ hxP)
    have hxy : f x y' = 0 := by
      rw [← hφ, map_sub, map_smul, hφ, hφ, smul_eq_mul, div_mul_cancel₀ _ hxx, sub_self]
    obtain ⟨a, ha⟩ := hN (-(f y' y') / f x x) (by rw [map_div₀, map_neg, ← hsy, ← hsy])
    have h1 : y' + a • x ∈ U := by
      refine hiso _ (P.add_mem hy'P (P.smul_mem _ hxP)) ?_
      rw [hadd, hadd', hadd', hsm, hsm, hsm', hsm', hxy, hz _ _ hxy, ← mul_assoc, ha,
        div_mul_cancel₀ _ hxx]
      ring
    have : y = (y' + a • x) + (f x y / f x x - a) • x := by
      simp only [y', sub_smul]; abel
    rw [this]
    exact Submodule.add_mem_sup h1 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
  have hx0 : x ≠ 0 := fun h => hxU (h ▸ U.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (k ∙ x)
  have h2 : U ⊓ (k ∙ x) = ⊥ := ((Submodule.disjoint_span_singleton' hx0).2 hxU).eq_bot
  rw [h2, finrank_bot, finrank_span_singleton hx0, ← hPe] at h1
  obtain ⟨m, hm⟩ := hev
  omega
end GlobalTheory.ModularLattice
