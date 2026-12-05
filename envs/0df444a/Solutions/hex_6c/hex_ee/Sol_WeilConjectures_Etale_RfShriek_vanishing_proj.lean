-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.vanishing_proj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:53.164765+00:00
-- url     : https://prove2.me/submissions/941909ae-17c1-4f6f-91d1-b88882a56fb4

import Mathlib
import Definitions.hex_6e.hex_3a.Def_WeilConjectures_Etale_RfShriekProj
import Theorems.hex_a3.hex_61.Thm_WeilConjectures_Etale_RfShriek_subsingleton_stalk_proj
import Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.vanishing_proj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Additivity

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Vanishing of $R^q\bar f_*j_!F$ above twice the fibre dimension -/
theorem _root_.solution {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
    [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q) :
    IsZero ((higherDirectImage fbar q).obj ((shriek j).obj F)) := by
  obtain ⟨N, hN⟩ := hN
  refine isZero_of_geomPt_fibers _ fun t ↦ ?_
  have : Subsingleton (Spec (.of (SeparableClosure (S.residueField t)))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum _))
  have hs : (S.descResidueField (Scheme.stalkClosedPointTo (geomPt S t))).hom.IsIntegral := by
    rw [show geomPt S t = Spec.map (CommRingCat.ofHom (algebraMap (S.residueField t)
        (SeparableClosure (S.residueField t)))) ≫ S.fromSpecResidueField t from rfl,
      isIntegral_descResidueField_iff]
    exact fun x ↦ Algebra.IsIntegral.isIntegral x
  have := subsingleton_stalk_proj j fbar K hproj d hd ℓ hℓ F N hN q hq (geomPt S t) hs
  exact AddCommGrpCat.isZero_of_subsingleton _

end WeilConjectures.Etale.RfShriek
end

end
