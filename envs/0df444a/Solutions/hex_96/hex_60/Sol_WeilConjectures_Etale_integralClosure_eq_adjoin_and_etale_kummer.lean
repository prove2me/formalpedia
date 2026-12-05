-- Prove2me | solution 1 for WeilConjectures.Etale.integralClosure_eq_adjoin_and_etale_kummer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:58:02.222153+00:00
-- url     : https://prove2.me/submissions/d121efcb-c6bf-4f57-afc8-453c62f3fd8d

import Mathlib
import Theorems.hex_a2.hex_53.Thm_WeilConjectures_Etale_adjoin_uniformizer_root_isDiscreteValuationRing
import Theorems.hex_c9.hex_df.Thm_WeilConjectures_Etale_etale_adjoin_roots_of_isUnit
import Theorems.hex_f3.hex_8c.Thm_WeilConjectures_Etale_isFractionRing_of_adjoin_eq_top

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.integralClosure_eq_adjoin_and_etale_kummer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Integral closure in a Kummer extension of a discrete valuation field -/
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (π : O) (hπ : Irreducible π) (n : ℕ) (hn0 : n ≠ 0)
    (hn : IsUnit (n : O)) {κ : Type} [Finite κ] (a : κ → O) (k₀ : κ) (ha₀ : a k₀ = π)
    (ha : ∀ k, k ≠ k₀ → IsUnit (a k)) (K F₂ : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    [Field F₂] [Algebra O F₂] [Algebra K F₂] [IsScalarTower O K F₂] (w : κ → F₂)
    (hw : ∀ k, w k ^ n = algebraMap O F₂ (a k)) (hgen : Algebra.adjoin K (Set.range w) = ⊤) :
    IsDiscreteValuationRing (Algebra.adjoin O {w k₀}) ∧
      (Algebra.adjoin (Algebra.adjoin O {w k₀}) (Set.range w)).restrictScalars O =
        integralClosure O F₂ ∧
      Module.Finite O (integralClosure O F₂) ∧
      Algebra.Etale (Algebra.adjoin O {w k₀}) (Algebra.adjoin (Algebra.adjoin O {w k₀})
        (Set.range w)) := by
  classical
  haveI : FaithfulSMul O F₂ := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq O K F₂]
    exact (algebraMap K F₂).injective.comp (IsFractionRing.injective O K)
  obtain ⟨hdvr, -, -⟩ := adjoin_uniformizer_root_isDiscreteValuationRing O F₂ π hπ n hn0 (w k₀)
    (by rw [hw, ha₀])
  haveI : IsDiscreteValuationRing (Algebra.adjoin O {w k₀}) := hdvr
  haveI : FaithfulSMul (Algebra.adjoin O {w k₀}) F₂ :=
    (faithfulSMul_iff_algebraMap_injective _ F₂).mpr Subtype.val_injective
  have hwk₀ : w k₀ ∈ Algebra.adjoin O {w k₀} := Algebra.subset_adjoin rfl

  let w' : {k // k ≠ k₀} → F₂ := fun k ↦ w k.1
  have hrange : Algebra.adjoin (Algebra.adjoin O {w k₀}) (Set.range w) =
      Algebra.adjoin (Algebra.adjoin O {w k₀}) (Set.range w') := by
    have hr : Set.range w = insert (w k₀) (Set.range w') := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k = k₀
        · rw [hk]
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨⟨k, hk⟩, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨k₀, rfl⟩
        · exact ⟨k.1, rfl⟩
    rw [hr]
    exact Algebra.adjoin_insert_algebraMap (R := Algebra.adjoin O {w k₀}) (A := F₂)
      ⟨w k₀, hwk₀⟩ (Set.range w')
  obtain ⟨het, hno, hic⟩ := etale_adjoin_roots_of_isUnit (Algebra.adjoin O {w k₀}) F₂ n
    (by simpa using hn.map (algebraMap O (Algebra.adjoin O {w k₀})))
    (κ := {k // k ≠ k₀}) (b := fun k ↦ algebraMap O (Algebra.adjoin O {w k₀}) (a k.1))
    (fun k ↦ (ha k.1 k.2).map _) (w := w') (fun k ↦ hw k.1)
  rw [← hrange] at het hno hic
  set E := Algebra.adjoin (Algebra.adjoin O {w k₀}) (Set.range w) with hE
  haveI := het
  haveI := hno
  haveI := hic

  have hE₀ : E.restrictScalars O = Algebra.adjoin O (Set.range w) := by
    have := Algebra.adjoin_union_eq_adjoin_adjoin O {w k₀} (Set.range w)
    rw [Set.union_eq_right.mpr
      (Set.singleton_subset_iff.mpr (Set.mem_range_self k₀) : {w k₀} ⊆ Set.range w)] at this
    exact this.symm
  have hint : ∀ k, IsIntegral O (w k) := fun k ↦
    ⟨X ^ n - C (a k), monic_X_pow_sub_C (a k) hn0, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hw, sub_self]⟩

  haveI : FaithfulSMul E F₂ :=
    (faithfulSMul_iff_algebraMap_injective E F₂).mpr Subtype.val_injective
  have hfrac : IsFractionRing E F₂ := by
    refine IsFractionRing.of_field E F₂ fun z ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := isFractionRing_of_adjoin_eq_top w hgen
      (E.toSubring) (fun x ↦ by
        have : algebraMap O F₂ x ∈ E.restrictScalars O := by
          rw [hE₀]; exact Subalgebra.algebraMap_mem _ x
        exact this)
      (fun k ↦ Algebra.subset_adjoin ⟨k, rfl⟩) z
    exact ⟨(⟨x, hx⟩ : E), (⟨y, hy⟩ : E), rfl⟩
  have hcl : Algebra.adjoin O (Set.range w) = integralClosure O F₂ := by
    refine le_antisymm (Algebra.adjoin_le ?_) fun x hx ↦ ?_
    · rintro _ ⟨k, rfl⟩
      exact hint k
    · have hxB : IsIntegral (Algebra.adjoin O {w k₀}) x := hx.tower_top
      have hxE : IsIntegral E x := hxB.tower_top
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := E) (K := F₂)).mp hxE
      rw [← hE₀, ← hy]
      exact y.2
  refine ⟨hdvr, hE₀.trans hcl, ?_, het⟩
  rw [← hcl]
  exact Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range w)
    fun _ ⟨k, hk⟩ ↦ hk ▸ hint k

end WeilConjectures.Etale
end

end
