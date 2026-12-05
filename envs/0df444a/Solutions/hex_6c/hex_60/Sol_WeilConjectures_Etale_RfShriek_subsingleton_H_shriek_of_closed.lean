-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:01.167074+00:00
-- url     : https://prove2.me/submissions/9a393fb4-e3a3-4976-b6a3-254e3e86bfa1

import Mathlib
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Theorems.hex_e0.hex_e8.Thm_WeilConjectures_TraceFormula_Additivity_isZero_pullback_pushforward_shriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

open WeilConjectures.TraceFormula

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Cohomology of $j_!F$ vanishes above twice the dimension of a closed subscheme containing $U$ -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {U P Z : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (ι : Z ⟶ P) [IsClosedImmersion ι]
    (hsub : Set.range j.base ⊆ Set.range ι.base) {N n : ℕ} (a : Z ⟶ Proj.PS K N) [IsFinite a]
    (hdim : topologicalKrullDim Z ≤ n) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U)
    (hF : IsConstructibleTorsion ((shriek j).obj F)) (hℓF : ℓ • 𝟙 F = 0) (r : ℕ)
    (hr : 2 * n < r) : Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  let G := (shriek j).obj F
  have hS := excision_shortExact ι G

  have hE : IsEmpty ↑(pullback (j ≫ 𝟙 P) (jCompl ι)) := ⟨fun z ↦ by
    have hz : (pullback.fst (j ≫ 𝟙 P) (jCompl ι)).base z ∈
        Set.range (pullback.fst (j ≫ 𝟙 P) (jCompl ι)) := ⟨z, rfl⟩
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι] at hz
    have hz' : j.base ((pullback.fst (j ≫ 𝟙 P) (jCompl ι)).base z) ∉ Set.range ι.base := by
      simpa [openCompl] using hz
    exact hz' (hsub ⟨_, rfl⟩)⟩
  have h0 := Additivity.isZero_pullback_pushforward_shriek (jCompl ι) (𝟙 P) j F hE
  have h0' : IsZero ((restr (jCompl ι)).obj G) :=
    (h0.of_iso ((smallEtalePullback (jCompl ι)).mapIso
      ((smallEtalePushforwardId P).app G).symm)).of_iso ((restrIsoPullback (jCompl ι)).app G)
  have h₁ : Subsingleton ((excisionComplex ι G).X₁.H r) :=
    Finiteness.subsingleton_H_of_isZero ((shriek (jCompl ι)).map_isZero h0') r
  have h₃ : Subsingleton ((excisionComplex ι G).X₃.H r) := by
    have := subsingleton_H_of_finite_PS a hdim ℓ hℓ ((smallEtalePullback ι).obj G)
      (isConstructibleTorsion_pullback ι hF)
      (TorsionKilling.nsmul_id_map _ (TorsionKilling.nsmul_id_map (shriek j) hℓF)) r hr
    exact (HClosedEquiv ι ((smallEtalePullback ι).obj G) r).toEquiv.subsingleton
  exact Finiteness.subsingleton_H_middle hS r

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek
end

end
