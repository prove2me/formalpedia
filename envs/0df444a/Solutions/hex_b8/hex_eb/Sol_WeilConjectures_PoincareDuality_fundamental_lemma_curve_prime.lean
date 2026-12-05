-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.fundamental_lemma_curve_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:52:28.239848+00:00
-- url     : https://prove2.me/submissions/af9df9b2-5110-44c0-8b77-3799258e3639

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality
import Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
import Theorems.hex_82.hex_99.Thm_WeilConjectures_Etale_RfShriek_exists_closure_subscheme
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_6c.hex_60.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_closed
import Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell
import Theorems.hex_59.hex_94.Thm_WeilConjectures_PoincareDuality_exists_kill_hc
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.fundamental_lemma_curve_prime`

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

theorem exists_closedImmersion_PS_of_locallyProjective {K : Type} [Field K] {P : Scheme.{0}}
    (g : P ⟶ Spec (.of K)) (hproj : TraceFormula.Additivity.LocallyProjective K g) :
    ∃ (N : ℕ) (a : P ⟶ Proj.PS K N), IsClosedImmersion a := by
  haveI : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  haveI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨A, _, -, -, u, hu, N, jP, hjP, hx, -⟩ := hproj (Classical.arbitrary _)

  have hsurj : Function.Surjective u.base := fun y ↦ by
    obtain ⟨z, -⟩ := hx
    exact ⟨z, Subsingleton.elim _ _⟩
  haveI : IsIso u := (isIso_iff_isOpenImmersion_and_surjective u).mpr ⟨hu, ⟨hsurj⟩⟩
  letI : Algebra K A := (Spec.preimage u).hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap K A)) = u := by
    rw [← Spec.map_preimage u]
    rfl
  have h := ProjSpace.isPullback_map K A N
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [hψ]
    infer_instance
  haveI : IsIso (ProjSpace.map K A N) := h.isIso_fst_of_isIso
  haveI := hjP
  exact ⟨N, inv (pullback.snd u g) ≫ jP ≫ ProjSpace.map K A N, inferInstance⟩

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

theorem hc_vanishing_field_proj_ell (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F) (hℓF : ℓ • 𝟙 F = 0)
    (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian P := {}
  obtain ⟨N, a, ha⟩ := exists_closedImmersion_PS_of_locallyProjective g hproj
  obtain ⟨Z, ι, hι, hsub, hdimZ⟩ := exists_closure_subscheme j g
  haveI := ha
  haveI := hι
  exact subsingleton_H_shriek_of_closed j ι hsub (ι ≫ a) (hdimZ.trans hd) ℓ hℓ F
    (isConstructibleTorsion_shriek_of_isConstructible j hF) hℓF r hr

theorem hc_vanishing_field_proj (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  obtain ⟨N, hN⟩ := hN
  exact subsingleton_H_shriek_of_ell j ℓ d
    (fun G hG hℓG r hr ↦ hc_vanishing_field_proj_ell j g hproj d hd ℓ hℓ G hG hℓG r hr)
    N F hF hN r hr

end Absolute

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}}
  (j : U ⟶ P)
  [IsOpenImmersion j]

theorem hc_vanishing_field {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) :=

  hc_vanishing_field_proj j g hproj d hd ℓ hℓ F hF hN r hr

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

theorem isConstructibleTorsion_shriekGen_of_isAffine {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsAffine V] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek_of_isAffine j (isFiniteLocallyConstant_constant V _))

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

include g in

theorem hc_vanishing (hℓ : (ℓ : K) ≠ 0) (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    [SmoothOfRelativeDimension d (jCompl i ≫ g)]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :=

  RfShriek.hc_vanishing_field (jCompl i) g hproj d
    (TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (jCompl i ≫ g) d) ℓ hℓ F hF hN r hr

end Steps

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

end Functoriality

set_option maxHeartbeats 400000 in

/-- The fundamental lemma for curves -/
theorem _root_.solution : FundamentalLemma ℓ 1 := by
  intro K _ _ hℓ Xb Zc g i _ _ hproj _ V j _ ν v hv
  haveI : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  obtain ⟨W, h, hh, hW, hvW, h01⟩ := exists_kill_hc ℓ g i hℓ j ν v
  haveI := hh
  haveI := hW
  refine ⟨W, h, hh, hW, hvW, fun q hq ↦ ?_⟩

  have hzero : Subsingleton (SmallEtaleCohomology Xb
      ((shriek (jCompl i)).obj (shriekGen ℓ (h ≫ j) ν)) q) → hcMap i (shriekGenMap ℓ j h ν) q = 0 :=
    fun hs ↦ AddMonoidHom.ext fun x ↦ (congrArg _ (@Subsingleton.elim _ hs x 0)).trans (map_zero _)
  rcases q with _ | _ | _ | q
  · exact h01 0 (by omega)
  · exact h01 1 (by omega)
  · exact absurd rfl hq
  · have hF : IsConstructibleTorsion (shriekGen ℓ (h ≫ j) ν) :=
      isConstructibleTorsion_shriekGen_of_isAffine ℓ (h ≫ j) ν
    exact hzero (hc_vanishing ℓ i g hℓ hproj 1 _ hF ⟨ν + 1, shriekGen_torsion ℓ (h ≫ j) ν⟩ _
      (by omega))

end FundCurve

end WeilConjectures.PoincareDuality
end

end
