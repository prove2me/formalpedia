-- Prove2me | solution 1 for WeilConjectures.Etale.B7.ext_basicOpen_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:41.206907+00:00
-- url     : https://prove2.me/submissions/f4d0d414-e992-4c4b-b32f-6fd0af462f4f

import Mathlib
import Definitions.hex_2e.hex_30.Def_WeilConjectures_Etale_OpenRestrictionExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.ext_basicOpen_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section ZGY0

variable {S : Type u} [CommRing S]

local notation "𝕏" => Torsor.SpecR S

/-- Zariski-local vanishing plus vanishing of $H^1$ on basic opens gives vanishing on basic opens -/
theorem _root_.solution (G : FiniteFields.Etale.SmallEtaleAbelianSheaf 𝕏)
    (hZar : ∀ (q : ℕ) (O : (𝕏).Opens)
      (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1)) (P : 𝕏), P ∈ O →
        ∃ u : S, P ∈ PrimeSpectrum.basicOpen u ∧ ∃ hle : (PrimeSpectrum.basicOpen u : (𝕏).Opens) ≤ O,
          resO hle ξ = 0)
    (h1 : ∀ (h : S) (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE (bO S h))) G 1), ξ = 0)
    (q : ℕ) : ∀ (O : (𝕏).Opens), (∃ h : S, O = bO S h) →
      ∀ ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1), ξ = 0 := by
  induction q with
  | zero =>
    rintro O ⟨h, rfl⟩ ξ
    exact h1 h ξ
  | succ q ih =>
    rintro O ⟨h, rfl⟩ ξ

    have hDle : ∀ a b : S, bO S (a * b) ≤ bO S a := fun a b ↦ by
      intro x hx
      exact (PrimeSpectrum.basicOpen_mul_le_left a b) hx
    let A : Set S := {f | resO (hDle h f) ξ = 0}
    have hzero : (0 : S) ∈ A := by
      have : IsEmpty (oE (bO S (h * 0))).left := by
        rw [mul_zero]
        refine ⟨fun x ↦ ?_⟩
        have := x.2
        simp at this
      exact ext_eq_zero_of_isEmpty _ _
    have hsmul : ∀ (r f : S), f ∈ A → r * f ∈ A := by
      intro r f hf
      have hle : bO S (h * (r * f)) ≤ bO S (h * f) := by
        rw [show h * (r * f) = h * f * r by ring]
        exact hDle _ _
      change resO (hDle h (r * f)) ξ = 0
      rw [← resO_resO hle (hDle h f), hf, resO, Ext.comp_zero]
    have hadd : ∀ (f g : S), f ∈ A → g ∈ A → f + g ∈ A := by
      intro f g hf hg
      let c := h * (f + g)
      let a := c * f
      let b := c * g
      have ha : bO S a ≤ bO S c := hDle _ _
      have hb : bO S b ≤ bO S c := hDle _ _
      have haf : bO S a ≤ bO S (h * f) := by
        rw [show a = h * f * (f + g) by ring]; exact hDle _ _
      have hbg : bO S b ≤ bO S (h * g) := by
        rw [show b = h * g * (f + g) by ring]; exact hDle _ _
      have hcov : bO S c ≤ bO S a ⊔ bO S b := by
        intro x hx
        by_contra hn
        simp only [TopologicalSpace.Opens.mem_sup, not_or] at hn
        have hxa : a ∈ x.asIdeal := by
          by_contra h'
          exact hn.1 h'
        have hxb : b ∈ x.asIdeal := by
          by_contra h'
          exact hn.2 h'
        have hxc : c ∉ x.asIdeal := hx
        have hf' : f ∈ x.asIdeal := ((x.isPrime.mem_or_mem hxa).resolve_left hxc)
        have hg' : g ∈ x.asIdeal := ((x.isPrime.mem_or_mem hxb).resolve_left hxc)
        exact hxc (x.asIdeal.mul_mem_left h (x.asIdeal.add_mem hf' hg'))
      let ξc := resO (hDle h (f + g)) ξ
      have hres : mvRes (Scheme.smallEtaleTopology 𝕏) G (oHom ha) (oHom hb) (q + 1 + 1) ξc = 0 := by
        rw [mvRes_apply]
        refine Prod.ext ?_ ?_
        · change resO ha ξc = 0
          rw [resO_resO, ← resO_resO haf (hDle h f), hf, resO, Ext.comp_zero]
        · change resO hb ξc = 0
          rw [resO_resO, ← resO_resO hbg (hDle h g), hg, resO, Ext.comp_zero]
      obtain ⟨y, hy⟩ := (mv_exact_delta (Scheme.smallEtaleTopology 𝕏) G (isPullback_oHom ha hb)
        (ofTwoArrows_oHom_mem ha hb hcov) (q + 1) ξc).1 hres
      have hy0 : y = 0 := ih _ ⟨a * b, (PrimeSpectrum.basicOpen_mul a b).symm⟩ y
      change ξc = 0
      rw [← hy, hy0, map_zero]
    let I : Ideal S :=
      { carrier := A, zero_mem' := hzero, add_mem' := fun {f g} ↦ hadd f g,
        smul_mem' := fun r f hf ↦ hsmul r f hf }

    have hrad : h ∈ I.radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hIP, hP⟩
      by_contra hhP
      obtain ⟨u, hu, hle, hξu⟩ := hZar (q + 1) (bO S h) ξ ⟨P, hP⟩ hhP
      have huI : u ∈ I := by
        change resO (hDle h u) ξ = 0
        have hle' : bO S (h * u) ≤ bO S u := by
          rw [mul_comm]; exact hDle _ _
        rw [← resO_resO hle' hle, hξu, resO, Ext.comp_zero]
      exact hu (hIP huI)
    obtain ⟨n, hn⟩ := hrad
    have hn' : resO (hDle h (h ^ n)) ξ = 0 := hn
    have e : bO S (h * h ^ n) = bO S h := by
      rw [← pow_succ']
      exact PrimeSpectrum.basicOpen_pow _ _ (Nat.succ_pos n)
    exact resO_eq_self_of_eq e.symm (hDle h (h ^ n)) ξ hn'

end ZGY0

end WeilConjectures.Etale.B7
end

end
