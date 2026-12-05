-- Prove2me | solution 1 for WeilConjectures.Etale.DimClosure.length_le_of_last_subset
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:03.931977+00:00
-- url     : https://prove2.me/submissions/5da05c50-9670-4cf8-a412-2a80e024892a

import Mathlib
import Definitions.hex_d8.hex_31.Def_WeilConjectures_Etale_DimClosure
import Theorems.hex_ce.hex_1c.Thm_WeilConjectures_Etale_DimClosure_exists_specializes_of_mem_closure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DimClosure.length_le_of_last_subset`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra

namespace WeilConjectures.Etale.DimClosure

section Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

include g in

/-- Chains of irreducible closed subsets ending in the closure of an open set are bounded by the dimension of the open -/
theorem _root_.solution {S : Set X} (hS : IsOpen S)
    (L : LTSeries (IrreducibleCloseds X)) (hL : (L.last : Set X) ⊆ closure S) :
    (L.length : WithBot ℕ∞) ≤ topologicalKrullDim S := by

  let y : Fin (L.length + 1) → X := fun i ↦ (L i).isIrreducible.genericPoint
  have hy : ∀ i, closure {y i} = (L i : Set X) := fun i ↦
    (L i).isIrreducible.closure_genericPoint (L i).isClosed
  have hyL : ∀ i, y i ∈ (L i : Set X) := fun i ↦ by
    rw [← hy i]; exact subset_closure rfl
  have hspec : ∀ {i j : Fin (L.length + 1)}, i ≤ j → y j ⤳ y i := fun {i j} hij ↦ by
    rw [specializes_iff_mem_closure, hy j]
    exact (SetLike.coe_subset_coe.2 (L.monotone hij)) (hyL i)
  have hηS : y (Fin.last _) ∈ closure S := hL (hyL _)
  obtain ⟨ξ, hξS, hξη⟩ := exists_specializes_of_mem_closure g hS hηS
  have hξ : ∀ i, ξ ⤳ y i := fun i ↦ hξη.trans (hspec (Fin.le_last i))

  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y 0) trivial
  have hyV : ∀ i, y i ∈ V := fun i ↦ (hspec (Fin.zero_le i)).mem_open V.isOpen hzV
  have hξV : ξ ∈ V := (hξ 0).mem_open V.isOpen hzV
  obtain ⟨_, _⟩ := exists_algebra_finiteType g hV
  let A := Γ(X, V)
  let e : V ≃ₜ PrimeSpectrum A := hV.isoSpec.hom.homeomorph
  have hle : ∀ {a b : X} (ha : a ∈ V) (hb : b ∈ V), a ⤳ b → e ⟨a, ha⟩ ≤ e ⟨b, hb⟩ :=
    fun ha hb h ↦ (PrimeSpectrum.le_iff_specializes _ _).2
      ((e.isInducing.specializes_iff).2 (IsInducing.subtypeVal.specializes_iff.1 h))
  let P : Fin (L.length + 1) → PrimeSpectrum A := fun i ↦ e ⟨y i, hyV i⟩
  let p : PrimeSpectrum A := e ⟨ξ, hξV⟩
  have hpP : ∀ i, p.asIdeal ≤ (P i).asIdeal := fun i ↦
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 (hle _ _ (hξ i))
  have hPlt : ∀ i : Fin L.length, P i.succ < P i.castSucc := fun i ↦ by
    refine lt_of_le_of_ne (hle _ _ (hspec (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)) fun h ↦ ?_
    have h' : y i.succ = y i.castSucc := congrArg Subtype.val (e.injective h)
    have h'' : L i.castSucc = L i.succ := SetLike.coe_injective (by rw [← hy, ← hy, h'])
    exact (L.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne h''

  let B := A ⧸ p.asIdeal
  let Q : Fin (L.length + 1) → PrimeSpectrum B := fun i ↦
    ⟨(P i).asIdeal.map (Ideal.Quotient.mk p.asIdeal),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hpP i)⟩
  have hQ : StrictMono fun i ↦ OrderDual.toDual (Q i) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ OrderDual.toDual_lt_toDual.2 ?_
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (Ideal.map_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 (hPlt i).le))
      fun h ↦ (hPlt i).ne (PrimeSpectrum.ext ?_)
    rw [← Ideal.comap_map_mk (hpP i.succ), ← Ideal.comap_map_mk (hpP i.castSucc)]
    exact congrArg (Ideal.comap (Ideal.Quotient.mk p.asIdeal)) h
  have h1 : (L.length : WithBot ℕ∞) ≤ ringKrullDim B := by
    rw [ringKrullDim, ← Order.krullDim_orderDual]
    exact Order.LTSeries.length_le_krullDim (LTSeries.mk L.length _ hQ)

  let O : Set (PrimeSpectrum A) := (fun x ↦ (e.symm x).1) ⁻¹' S
  have hO : IsOpen O := hS.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hpO : p ∈ O := by
    show (e.symm (e ⟨ξ, hξV⟩)).1 ∈ S
    convert hξS using 1
    exact congrArg Subtype.val (e.symm_apply_apply _)
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpO hO
  have hfp : f ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).1 hpf
  let fb : B := Ideal.Quotient.mk p.asIdeal f
  have hfb : fb ≠ 0 := fun h ↦ hfp (Ideal.Quotient.eq_zero_iff_mem.1 h)
  haveI : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K p.asIdeal) (Ideal.Quotient.mkₐ_surjective K _)
  have h2 := ringKrullDim_le_away (k := K) fb hfb

  let C := Localization.Away fb
  let ψ0 : PrimeSpectrum C → X := fun x ↦
    (e.symm (PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal)
      (PrimeSpectrum.comap (algebraMap B C) x))).1
  have hψ0 : IsInducing ψ0 :=
    IsInducing.subtypeVal.comp (e.symm.isInducing.comp
      ((PrimeSpectrum.comap_isInducing_of_surjective (S := B) (f := Ideal.Quotient.mk p.asIdeal)
        Ideal.Quotient.mk_surjective).comp
        (PrimeSpectrum.localization_comap_isInducing C (Submonoid.powers fb))))
  have hmem : ∀ x : PrimeSpectrum C, PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal)
      (PrimeSpectrum.comap (algebraMap B C) x) ∈
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := fun x ↦ by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal,
      PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_comap]
    exact fun h ↦ x.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit fb))
  have hψS : ∀ x, ψ0 x ∈ S := fun x ↦ hfO (hmem x)
  let ψ : PrimeSpectrum C → S := fun x ↦ ⟨ψ0 x, hψS x⟩
  have hψ : IsInducing ψ :=
    IsInducing.of_comp (hψ0.continuous.subtype_mk hψS) continuous_subtype_val hψ0
  have h3 := hψ.topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h3
  exact h1.trans (h2.trans h3)

end Geometry

end WeilConjectures.Etale.DimClosure
end

end
