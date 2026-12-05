-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.flat_of_quotients
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:42.923086+00:00
-- url     : https://prove2.me/submissions/48c7f15b-026d-47bf-a1cc-12968ccce7c8

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.flat_of_quotients`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

/-- Flatness of a composite of ring maps checked through an adic approximation -/
theorem _root_.solution {B S' T : Type u} [CommRing B] [CommRing S'] [CommRing T]
    [IsNoetherianRing B] [IsNoetherianRing T] (ψ : B →+* S') (φ : S' →+* T) (hψ : ψ.Flat)
    (I : Ideal B) (hjac : I.map (φ.comp ψ) ≤ Ideal.jacobson ⊥)
    (h1 : ∀ (m : ℕ) (t : T), ∃ s : S', t - φ s ∈ I.map (φ.comp ψ) ^ m)
    (h2 : ∀ (m : ℕ) (s : S'), φ s ∈ I.map (φ.comp ψ) ^ m → s ∈ I.map ψ ^ m) :
    (φ.comp ψ).Flat := by
  classical
  set K := I.map (φ.comp ψ) with hK
  let : Algebra B S' := ψ.toAlgebra
  have : Module.Flat B S' := hψ
  let : Algebra B T := (φ.comp ψ).toAlgebra
  change Module.Flat B T
  have hsm : ∀ (b : B) (t : T), b • t = φ (ψ b) * t := fun _ _ ↦ rfl
  have hsmS : ∀ (b : B) (s : S'), b • s = ψ b * s := fun _ _ ↦ rfl
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hrel ↦ ?_
  let Zs : Set (Fin l → B) := {v | ∑ i, f i * v i = 0}
  let emb : (Fin l → B) → (Fin l → T) := fun v i ↦ φ (ψ (v i))
  let ZT : Submodule T (Fin l → T) := Submodule.span T (emb '' Zs)

  have step1 : x ∈ ZT → Module.IsTrivialRelation f x := by
    intro hx
    obtain ⟨k, c, g, hg⟩ := Submodule.mem_span_set'.mp hx
    have hgv : ∀ j, ∃ v ∈ Zs, emb v = g j := fun j ↦ (g j).2
    choose v hvZ hv using hgv
    refine ⟨k, fun i j ↦ v j i, c, fun i ↦ ?_, fun j ↦ hvZ j⟩
    rw [← hg]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hv j, hsm, mul_comm]

  have step2 : (∀ n, x ∈ ZT ⊔ K ^ n • ⊤) → x ∈ ZT := by
    intro hn
    have hKr := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := (Fin l → T) ⧸ ZT) K hjac
    have hx : ZT.mkQ x ∈ (⨅ n : ℕ, K ^ n • ⊤ : Submodule T ((Fin l → T) ⧸ ZT)) := by
      refine Submodule.mem_iInf _ |>.mpr fun n ↦ ?_
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (hn n)
      rw [← hzw, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero ZT).mpr hz,
        zero_add]
      have hle : (K ^ n • ⊤ : Submodule T (Fin l → T)).map ZT.mkQ ≤ K ^ n • ⊤ := by
        rw [Submodule.map_smul'']
        exact smul_mono_right _ le_top
      exact hle ⟨w, hw, rfl⟩
    rw [hKr, Submodule.mem_bot, Submodule.mkQ_apply] at hx
    exact (Submodule.Quotient.mk_eq_zero ZT).mp hx
  apply step1
  apply step2
  intro n

  let N : Ideal B := Ideal.span (Set.range f)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (M := B) N
  have hAR : (I ^ (n + c) : Ideal B) ⊓ N ≤ I ^ n • N := by
    have := hc (n + c) (by omega)
    rw [smul_top_pow, smul_top_pow] at this
    rw [this, show n + c - c = n by omega]
    exact smul_mono_right _ inf_le_right

  have hs : ∀ i, ∃ s : S', x i - φ s ∈ K ^ (n + c) := fun i ↦ h1 _ _
  choose s hs using hs
  have hφsum : φ (∑ i, f i • s i) ∈ K ^ (n + c) := by
    have h0 : ∑ i, φ (ψ (f i)) * x i = 0 := by simpa only [hsm] using hrel
    have : φ (∑ i, f i • s i) = ∑ i, φ (ψ (f i)) * (φ (s i) - x i) := by
      rw [map_sum]
      simp only [hsmS, map_mul, mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    rw [this]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ ?_
    rw [← neg_sub]
    exact neg_mem (hs i)
  have hmemS := h2 _ _ hφsum
  obtain ⟨u, hu⟩ : (I ^ (n + c)).FG := IsNoetherian.noetherian _
  rw [← Ideal.map_pow, ← hu, Ideal.map_span] at hmemS
  have himg : ψ '' (u : Set B) = Set.range (fun q : u ↦ ψ q) := by
    ext y
    simp
  rw [himg] at hmemS
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmemS

  let F : Fin l ⊕ u → B := Sum.elim f (fun q ↦ -(q : B))
  let X : Fin l ⊕ u → S' := Sum.elim s z
  have hrelS : ∑ ι, F ι • X ι = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [F, X, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, sub_eq_zero, ← hz]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hsmS, mul_comm]
  obtain ⟨k, a, y, hxy, hFa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := B) (M := S') hrelS
  have hmemN : ∀ j, ∑ i, f i * a (Sum.inl i) j ∈ (I ^ n • N : Submodule B B) := by
    intro j
    apply hAR
    refine ⟨?_, ?_⟩
    · have := hFa j
      rw [Fintype.sum_sum_type] at this
      simp only [F, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
      rw [add_neg_eq_zero] at this
      rw [this]
      exact Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_right _ _ (hu ▸ Ideal.subset_span q.2)
    · exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i ↦ a (Sum.inl i) j, by
        simp only [mul_comm]⟩
  have hw : ∀ j, ∃ w : Fin l → B, (∀ i, w i ∈ I ^ n) ∧
      ∑ i, f i * a (Sum.inl i) j = ∑ i, w i * f i := by
    intro j
    obtain ⟨w, hwI, hw⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (I ^ n) f _).mp (hmemN j)
    refine ⟨w, hwI, ?_⟩
    rw [← hw, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
  choose w hwI hwsum using hw
  let A' : Fin l → T := ∑ j, φ (y j) • emb (fun i ↦ a (Sum.inl i) j - w j i)
  have hA' : A' ∈ ZT := by
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    change ∑ i, f i * (a (Sum.inl i) j - w j i) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, hwsum j, mul_comm, sub_self]
  rw [show x = A' + (x - A') by abel]
  refine Submodule.add_mem_sup hA' (pi_mem_smul_top _ _ fun i ↦ ?_)
  have hsi : φ (s i) = ∑ j, φ (ψ (a (Sum.inl i) j)) * φ (y j) := by
    have := hxy (Sum.inl i)
    simp only [X, Sum.elim_inl] at this
    rw [this, map_sum]
    simp only [hsmS, map_mul]
  have heq : (x - A') i = (x i - φ (s i)) + ∑ j, φ (y j) * φ (ψ (w j i)) := by
    simp only [A', emb, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      hsi, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_comm (φ (y _))]
    ring
  rw [heq]
  refine add_mem (Ideal.pow_le_pow_right (by omega) (hs i))
    (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_)
  rw [hK, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (hwI j i)

variable {S : Type u} [CommRing S] (J : Ideal S)

end WeilConjectures.Etale.HenselNoeth
end

end
