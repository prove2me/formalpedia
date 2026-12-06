-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.pnFin_succ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:48:32.596652+00:00
-- url     : https://prove2.me/submissions/6caa8487-5ad9-4008-8590-6a21d7275aad

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_2f.hex_a7.Def_WeilConjectures_P1Proper_HigherDirectImageExactness
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu
import Definitions.hex_f8.hex_39.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy2
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_a4.hex_47.Thm_WeilConjectures_Etale_TorsionKilling_mono_unit_of_lift
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_f2.hex_32.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_of_push
import Theorems.hex_e0.hex_bc.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_succ_of_shortExact
import Theorems.hex_9e.hex_a6.Thm_WeilConjectures_TraceFormula_Proj_exists_lift_mu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.pnFin_succ`

SGA 4, Exp. XIV, 1.7, 1.9 and 1.10 (injection into the pushforward along a finite surjective morphism, Leray spectral sequence, induction on the dimension). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
  FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

include hS in
/-- `H^0(F) ↪ H^0(G)` for `F ↪ G`. -/
theorem finite_H_zero_of_shortExact (h₂ : Finite (S.X₂.H 0)) : Finite (S.X₁.H 0) := by
  have : Mono S.f := hS.mono_f
  refine Finite.of_injective (Sheaf.H.map S.f 0) fun x y hxy ↦ ?_
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply] at hxy
  rw [← Ext.mk₀_homEquiv₀_apply x, ← Ext.mk₀_homEquiv₀_apply y] at hxy ⊢
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at hxy
  rw [(cancel_mono S.f).1 (Ext.homEquiv₀.symm.injective hxy)]

end Shift

end WeilConjectures.TraceFormula.ModEll

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Lemmas

variable {ℓ}

lemma nsmul_id_eq_zero_of_epi {Z : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Z} (π : A ⟶ B)
    [Epi π] (hA : ℓ • 𝟙 A = 0) : ℓ • 𝟙 B = 0 := by
  rw [← cancel_epi π, Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← Category.id_comp π,
    ← Preadditive.nsmul_comp, hA, zero_comp]

lemma shortExact_cokernel' {Z : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Z} (f : A ⟶ B) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel f

lemma exists_lam_field (Ω : Type) [Field Ω] [Infinite Ω] (n : ℕ) :
    ∃ lam : Fin n → Ω, ∀ s t, s ≠ t → IsUnit (lam s - lam t) := by
  let e := Infinite.natEmbedding Ω
  refine ⟨fun t ↦ e t, fun s t hst ↦ isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h ↦ hst ?_)⟩
  exact Fin.ext (e.injective h)

end Lemmas

section Induction

variable {ℓ} (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

include hrad hc hv hℓ in
/-- **The step `N → N + 1`** (SGA 4 XIV 1.7, 1.9, 1.10): `G ↪ μ_* μ^* G` for the finite surjective
`μ : ℙ^N × ℙ¹ ⟶ ℙ^{N+1}` (points lift, `exists_lift_mu`), `H^i(μ_* μ^* G) = H^i(ℙ^N × ℙ¹, μ^* G)` finite by Leray for
`p₁` and the induction hypothesis, then induction on `i` along the short exact sequence. -/
theorem _root_.solution (N : ℕ)
    (hN : ∀ G : SmallEtaleAbelianSheaf (PS Ω N), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, Finite (G.H i)) :
    ∀ i : ℕ, ∀ G : SmallEtaleAbelianSheaf (PS Ω (N + 1)), IsConstructibleTorsion G →
      ℓ • 𝟙 G = 0 → Finite (G.H i) := by
  let m := μ Ω N
  obtain ⟨lam, hlam⟩ := exists_lam_field Ω (N + 3)
  have : IsFinite m := isFinite_μ lam hlam
  have hpush : ∀ G : SmallEtaleAbelianSheaf (PS Ω (N + 1)), IsConstructibleTorsion G →
      ℓ • 𝟙 G = 0 → ∀ i : ℕ,
        Finite (((smallEtalePushforward m).obj ((smallEtalePullback m).obj G)).H i) := by
    intro G hG hℓG i
    let F := (smallEtalePullback m).obj G
    have hF : IsConstructibleTorsion F := isConstructibleTorsion_pullback m hG
    have hℓF : ℓ • 𝟙 F = 0 := nsmul_id_map (smallEtalePullback m) hℓG
    have h := finite_H_of_push (p₁ Ω N) F 2 (fun b hb ↦ hv Ω hℓ N F hF hℓF b hb)
      (fun b a ↦ hN _ (hc Ω hℓ N F hF hℓF b) (nsmul_id_map (higherDirectImage (p₁ Ω N) b) hℓF) a)
      i
    exact Finite.of_equiv _ (HFiniteEquiv m F i).toEquiv.symm
  intro i
  induction i with
  | zero =>
    intro G hG hℓG
    let u := (smallEtalePullbackPushforwardAdjunction m).unit.app G
    have : Mono u := TorsionKilling.mono_unit_of_lift m (fun _ _ _ s ↦ WeilConjectures.TraceFormula.Proj.exists_lift_mu s) G
    have hS := shortExact_cokernel' u
    exact finite_H_zero_of_shortExact hS (hpush G hG hℓG 0)
  | succ i ih =>
    intro G hG hℓG
    let G' := (smallEtalePushforward m).obj ((smallEtalePullback m).obj G)
    let u := (smallEtalePullbackPushforwardAdjunction m).unit.app G
    have : Mono u := TorsionKilling.mono_unit_of_lift m (fun _ _ _ s ↦ WeilConjectures.TraceFormula.Proj.exists_lift_mu s) G
    have hS := shortExact_cokernel' u
    have hG' : IsConstructibleTorsion G' :=
      isConstructibleTorsion_pushforward_finite hrad genericSepFactorHyp m
        (isConstructibleTorsion_pullback m hG)
    have hℓG' : ℓ • 𝟙 G' = 0 :=
      nsmul_id_map (smallEtalePushforward m) (nsmul_id_map (smallEtalePullback m) hℓG)
    have hC : IsConstructibleTorsion (cokernel u) := isConstructibleTorsion_cokernel u hG hG'
    have hℓC : ℓ • 𝟙 (cokernel u) = 0 := nsmul_id_eq_zero_of_epi (cokernel.π u) hℓG'
    exact finite_H_succ_of_shortExact hS i (ih _ hC hℓC) (hpush G hG hℓG (i + 1))

end Induction

end WeilConjectures.TraceFormula.ModEll
