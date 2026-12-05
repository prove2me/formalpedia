-- Prove2me | solution 1 for Algebra.ringKrullDim_atPrime_eq_add_fiber_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:14.351815+00:00
-- url     : https://prove2.me/submissions/f6f79d0d-a2f4-473f-a12c-9b559b6e965a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.ringKrullDim_atPrime_eq_add_fiber_of_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u v

namespace Algebra

/-- Dimension formula for flat maps of noetherian rings -/
theorem _root_.solution
    (R : Type u) (S : Type v) [hRingR : CommRing R] [hRingS : CommRing S]
    [hAlgebraRS : Algebra R S] [hNoetherianR : IsNoetherianRing R] [hNoetherianS : IsNoetherianRing S] [hFlatRS : Module.Flat R S]
    (p : Ideal R) [hPrimeP : p.IsPrime] (q : Ideal S) [hPrimeQ : q.IsPrime]
    (hqp : q.comap (algebraMap R S) = p) :
    ringKrullDim (Localization.AtPrime q) =
      ringKrullDim (Localization.AtPrime p) +
        ringKrullDim (Localization.AtPrime q ⧸
          p.map ((algebraMap S (Localization.AtPrime q)).comp (algebraMap R S))) ∧
    ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime q) := by
  let T := Localization.AtPrime q
  have localT : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T q
  have flatST : Module.Flat S T := IsLocalization.flat T q.primeCompl
  have flatRT : Module.Flat R T := Module.Flat.trans R S T
  have noetherianT : IsNoetherianRing T := inferInstance
  let m := IsLocalRing.maximalIdeal T
  have mPrime : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal T).isPrime
  have mOver : m.LiesOver p := by
    constructor
    have h1 : m.comap (algebraMap S T) = q := IsLocalization.AtPrime.under_maximalIdeal T q
    show p = m.comap (algebraMap R T)
    rw [IsScalarTower.algebraMap_eq R S T, ← Ideal.comap_comap, h1, hqp]
  let J : Ideal T := p.map (algebraMap R T)
  have hJ : J ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact le_of_eq mOver.over
  have quotientNontrivial : Nontrivial (T ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h ↦
      (IsLocalRing.maximalIdeal.isMaximal T).ne_top (top_le_iff.mp (h ▸ hJ)))
  have quotientLocal : IsLocalRing (T ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hmax : m.map (Ideal.Quotient.mk J) = IsLocalRing.maximalIdeal (T ⧸ J) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hheight := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m
  have hdim := congrArg (fun x : ℕ∞ ↦ (x : WithBot ℕ∞)) hheight
  rw [WithBot.coe_add, hmax, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)] at hdim
  have hJeq : p.map ((algebraMap S T).comp (algebraMap R S)) = J := by
    rw [← IsScalarTower.algebraMap_eq]
  rw [hJeq]
  constructor
  · exact hdim
  · calc
      ringKrullDim (Localization.AtPrime p) ≤
          ringKrullDim (Localization.AtPrime p) + ringKrullDim (T ⧸ J) :=
        le_add_of_nonneg_right (ringKrullDim_nonneg_of_nontrivial)
      _ = ringKrullDim T := hdim.symm

end Algebra
end

end
