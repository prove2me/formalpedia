-- Prove2me | solution 1 for WeilConjectures.Etale.traceDefect_linearSubst_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:47.254506+00:00
-- url     : https://prove2.me/submissions/4feeed01-a01c-4cdc-bd07-ca6e893c2cbe

import Mathlib
import Theorems.hex_34.hex_ce.Thm_WeilConjectures_Etale_constEnd_eq_map_of_connected
import Theorems.hex_04.hex_ec.Thm_WeilConjectures_Etale_exists_connected_path_generalLinearGroup
import Theorems.hex_47.hex_d1.Thm_WeilConjectures_Etale_linearSubstIso_hom_comp_structure
import Theorems.hex_38.hex_b2.Thm_WeilConjectures_Etale_linearSubstIso_isPullback
import Theorems.hex_87.hex_a1.Thm_WeilConjectures_Etale_linearSubstIso_one
import Theorems.hex_d0.hex_11.Thm_WeilConjectures_Etale_traceDefect_baseChange
import Theorems.hex_cc.hex_1c.Thm_WeilConjectures_Etale_traceDefect_refl
import Theorems.hex_f1.hex_69.Thm_WeilConjectures_Etale_RelativeModel_relativePolynomialModel_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.traceDefect_linearSubst_eq_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialModel relativePolynomialModel_locallyProjective)
open WeilConjectures.PoincareDuality (CurveTr.Lseq)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A linear automorphism of affine space preserves the top trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (g : Matrix.GeneralLinearGroup (Fin d) K) :
    traceDefect ℓ hℓ K d (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
      (linearSubstIso K d g) (linearSubstIso_hom_comp_structure K d g) = 𝟙 _ := by
  obtain ⟨B, _, _, hB, hconn, M, φ₀, φ₁, h0, h1⟩ := exists_connected_path_generalLinearGroup K d g

  have hcomp (ν : ℕ) :
      (traceDefect ℓ hℓ K d (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
        (linearSubstIso K d g) (linearSubstIso_hom_comp_structure K d g)).app ν =
      (traceDefect ℓ hℓ K d (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
        (linearSubstIso K d (Matrix.GeneralLinearGroup.map φ₀.toRingHom M))
        (linearSubstIso_hom_comp_structure K d (Matrix.GeneralLinearGroup.map φ₀.toRingHom M))).app ν := by

    obtain ⟨a, ha⟩ := constEnd_eq_map_of_connected (Spec (.of B)) ((CurveTr.Lseq ℓ).obj ν)
      ((traceDefect ℓ hℓ B d (relativePolynomialModel K B d) (relativePolynomialModel_locallyProjective K B d)
        (linearSubstIso B d M) (linearSubstIso_hom_comp_structure B d M)).app ν)

    have key (φ : B →ₐ[K] K) (g' : Matrix.GeneralLinearGroup (Fin d) K)
        (hg : Matrix.GeneralLinearGroup.map φ.toRingHom M = g') :
        (traceDefect ℓ hℓ K d (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
          (linearSubstIso K d g') (linearSubstIso_hom_comp_structure K d g')).app ν =
          (constantSheaf (smallEtaleSiteTopology (Spec (.of K))) Ab.{1}).map a := by
      obtain ⟨i, hJ, hP⟩ := WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange K φ d
      have hE := linearSubstIso_isPullback φ.toRingHom d M
      rw [hg] at hE
      have h2 := traceDefect_baseChange ℓ hℓ φ d (relativePolynomialModel K B d)
        (relativePolynomialModel_locallyProjective K B d) (relativePolynomialModel K K d)
        (relativePolynomialModel_locallyProjective K K d) hJ hP (linearSubstIso B d M)
        (linearSubstIso_hom_comp_structure B d M) (linearSubstIso K d g')
        (linearSubstIso_hom_comp_structure K d g') hE ν
      rw [ha] at h2
      have hn := (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom.naturality a
      rw [Functor.comp_map] at hn
      exact (cancel_epi (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom))
        ((CurveTr.Lseq ℓ).obj ν)).hom).mp (h2.symm.trans hn)
    exact (key φ₁ g h1).trans (key φ₀ _ rfl).symm

  rw [NatTrans.ext (funext hcomp)]
  exact traceDefect_refl ℓ hℓ K d (relativePolynomialModel K K d)
    (relativePolynomialModel_locallyProjective K K d)
    (linearSubstIso K d (Matrix.GeneralLinearGroup.map φ₀.toRingHom M))
    (linearSubstIso_hom_comp_structure K d (Matrix.GeneralLinearGroup.map φ₀.toRingHom M))
    (by rw [h0]; exact linearSubstIso_one K d)

end WeilConjectures.Etale
end

end
