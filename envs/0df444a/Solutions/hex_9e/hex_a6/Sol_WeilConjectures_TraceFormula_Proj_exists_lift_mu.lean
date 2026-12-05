-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.exists_lift_mu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:39:27.118164+00:00
-- url     : https://prove2.me/submissions/82538f9a-1300-4f3c-b7af-e32082a63dbc

import Mathlib
import Definitions.hex_31.hex_be.Def_WeilConjectures_TraceFormula_ProjMuLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.exists_lift_mu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {N : ℕ} {Ω : Type} [Field Ω]

/-- Points of projective space lift along multiplication -/
theorem _root_.solution [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ PS R (N + 1)) :
    ∃ t : Spec (.of Ω) ⟶ SP R N, t ≫ μ R N = a := by
  obtain ⟨k, hk⟩ := exists_top_le a
  let c : Fin (N + 1 + 1) → Γ(Spec (.of Ω), ⊤) := fun j ↦
    a.appLE (DX R (N + 1) k) ⊤ hk (rX R (N + 1) k j)
  have d2 : Describes a ⊤ c := Describes.of_le a k hk
  let d : Fin (N + 1 + 1) → Ω := fun j ↦ (Scheme.ΓSpecIso (.of Ω)).hom (c j)
  have hcd : ∀ j, c j = ψΩ (d j) := fun j ↦ by simp [d, ψΩ]
  have hdk : d k = 1 := by simp [d, c, rX_self]
  have hP : vecPoly d ≠ 0 := vecPoly_ne_zero (j := k) (by rw [hdk]; exact one_ne_zero)
  obtain ⟨F, G, hFG, hF, hG, hFd, hGd⟩ :=
    exists_factor (n := N) (vecPoly d) hP (natDegree_vecPoly_le d)
  let s := a ≫ ProjSpace.π R (N + 1)
  let fv : Fin (N + 1) → Γ(Spec (.of Ω), ⊤) := fun i ↦ ψΩ (F.coeff i)
  let gv : Fin (1 + 1) → Γ(Spec (.of Ω), ⊤) := fun e ↦ ψΩ (G.coeff e)
  have hf : ⨆ i, (Spec (.of Ω)).basicOpen (fv i) = ⊤ := iSup_basicOpen_ψ hF hFd
  have hg : ⨆ e, (Spec (.of Ω)).basicOpen (gv e) = ⊤ := iSup_basicOpen_ψ hG hGd
  let u := toPN s fv hf
  let v := toPN s gv hg
  let ℓ : Spec (.of Ω) ⟶ SP R N := pullback.lift u v (by rw [toPN_π, toPN_π])
  refine ⟨ℓ, ?_⟩
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hF hFd
  obtain ⟨e, he⟩ := exists_coeff_ne_zero hG hGd
  have du := describes_toPN s fv hf
  have dv := describes_toPN s gv hg
  have hui : ⊤ ≤ u ⁻¹ᵁ DX R N i := (basicOpen_ψ_eq_top hi).ge.trans (du.le i)
  have hve : ⊤ ≤ v ⁻¹ᵁ DX R 1 e := (basicOpen_ψ_eq_top he).ge.trans (dv.le e)
  have hW : (⊤ : (Spec (.of Ω)).Opens) ≤ ℓ ⁻¹ᵁ VS (i, e) := by
    rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      pullback.lift_fst, pullback.lift_snd]
    exact le_inf hui hve
  have d1 := ((describes_μ (i, e)).comp ℓ).res hW
  let φ : Γ(SP R N, VS (i, e)) →+* Γ(Spec (.of Ω), ⊤) :=
    (resT hW).hom.comp (ℓ.app (VS (i, e))).hom
  have hx : ∀ a' : Fin (N + 1), φ (xS (V := VS (i, e)) i inf_le_left a') * fv i = fv a' := by
    intro a'
    have e1 := du.ratio_eq i a' (basicOpen_ψ_eq_top hi).ge
    rw [resT_self, resT_self] at e1
    change resT hW (ℓ.app _ _) * _ = _
    rw [← appLE_eq_resT_app, appLE_appLE,
      appLE_congr_hom (pullback.lift_fst _ _ _) _ _ _ ((basicOpen_ψ_eq_top hi).ge.trans (du.le i))]
    exact e1
  have hy : ∀ b : Fin 2, φ (yS (V := VS (i, e)) e inf_le_right b) * gv e = gv b := by
    intro b
    have e1 := dv.ratio_eq e b (basicOpen_ψ_eq_top he).ge
    rw [resT_self, resT_self] at e1
    change resT hW (ℓ.app _ _) * _ = _
    rw [← appLE_eq_resT_app, appLE_appLE,
      appLE_congr_hom (pullback.lift_snd _ _ _) _ _ _ ((basicOpen_ψ_eq_top he).ge.trans (dv.le e))]
    exact e1
  have hF' : F.map ψΩ = C (fv i) * (vecPoly (xS (V := VS (i, e)) i inf_le_left)).map φ := by
    conv_lhs => rw [← vecPoly_coeff F hFd]
    rw [map_vecPoly, map_vecPoly, ← vecPoly_mul_left]
    congr 1
    funext a'
    exact ((mul_comm _ _).trans (hx a')).symm
  have hG' : G.map ψΩ = C (gv e) * (vecPoly (yS (V := VS (i, e)) e inf_le_right)).map φ := by
    conv_lhs => rw [← vecPoly_coeff G hGd]
    rw [map_vecPoly, map_vecPoly, ← vecPoly_mul_left]
    congr 1
    funext b
    exact ((mul_comm _ _).trans (hy b)).symm
  have hc : ∀ j, fv i * gv e * resT hW (ℓ.app (VS (i, e)) (cS (i, e) j)) = c j := by
    intro j
    have h1 : c j = ψΩ ((F * G).coeff j) := by rw [hcd, ← hFG, coeff_vecPoly_fin]
    rw [h1, ← Polynomial.coeff_map, Polynomial.map_mul, hF', hG', mul_mul_mul_comm, ← C_mul,
      ← Polynomial.map_mul, coeff_C_mul, Polynomial.coeff_map]
    rfl
  have d1' := d1.unit (fv i * gv e) ((isUnit_ψ hi).mul (isUnit_ψ he))
  have hfun : (fun j ↦ fv i * gv e * resT hW (ℓ.app (VS (i, e)) (cS (i, e) j))) = c :=
    funext hc
  rw [hfun] at d1'
  refine Describes.eq ?_ fun _ ↦ ⟨⊤, c, trivial, d1', d2⟩
  rw [Category.assoc, μ_π, πS, ← Category.assoc, pullback.lift_fst, toPN_π]

end WeilConjectures.TraceFormula.Proj
end

end
