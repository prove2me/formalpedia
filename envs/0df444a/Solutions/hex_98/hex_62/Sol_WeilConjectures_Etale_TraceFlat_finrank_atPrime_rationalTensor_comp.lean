-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.finrank_atPrime_rationalTensor_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:38.096885+00:00
-- url     : https://prove2.me/submissions/35383534-09f4-4740-948d-e314201451f0

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Definitions.hex_71.hex_7b.Def_WeilConjectures_Etale_TraceFlatCompositionRationalWeight
import Theorems.hex_31.hex_97.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_fibre_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.finrank_atPrime_rationalTensor_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.residueEquivOfSurjective from Definitions.hex_71.hex_7b.Def_WeilConjectures_Etale_TraceFlatCompositionRationalWeight

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat
open private residueEquivOfSurjective from Definitions.hex_71.hex_7b.Def_WeilConjectures_Etale_TraceFlatCompositionRationalWeight

/-- Lengths of local rings multiply along a flat extension at a rational point -/
theorem _root_.solution {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra R K] [Module.Finite K S] [Module.Flat R S]
    (hs : Function.Surjective (algebraMap R K))
    (q : Ideal (K ⊗[R] S)) [q.IsPrime] :
    letI := RingHom.ker_isPrime (algebraMap R K)
    Module.finrank K (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)) =
      Module.finrank K (Localization.AtPrime (RingHom.ker (algebraMap R K))) *
        Module.finrank K (Localization.AtPrime q) := by
  let := RingHom.ker_isPrime (algebraMap R K)
  let p := RingHom.ker (algebraMap R K)
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  let e := residueEquivOfSurjective hs
  let τ : p.Fiber S ≃ₐ[R] K ⊗[R] S := Algebra.TensorProduct.congr e (AlgEquiv.refl)
  let q' := q.comap τ.toRingHom
  let : q'.IsPrime := Ideal.comap_isPrime _ _
  have hq : q'.comap Algebra.TensorProduct.includeRight =
      q.comap (Algebra.TensorProduct.includeRight (R := R) (A := K)) := by
    ext x
    change τ (1 ⊗ₜ[R] x) ∈ q ↔ 1 ⊗ₜ[R] x ∈ q
    simp [τ]
  let loc := Localization.localAlgEquiv (R := R) q' q τ rfl
  have hd :
      Module.finrank p.ResidueField (Localization.AtPrime q') =
        Module.finrank K (Localization.AtPrime q) := by
    apply Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv loc.toRingEquiv
    ext r
    change algebraMap K (Localization.AtPrime q) (e (algebraMap R p.ResidueField r)) =
      loc (algebraMap p.ResidueField (Localization.AtPrime q')
        (algebraMap R p.ResidueField r))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, loc.commutes]
  let x : PrimeSpectrum S :=
    ⟨q'.comap Algebra.TensorProduct.includeRight, Ideal.comap_isPrime _ q'⟩
  let y : PrimeSpectrum S :=
    ⟨q.comap Algebra.TensorProduct.includeRight, Ideal.comap_isPrime _ q⟩
  have hxy : x = y := PrimeSpectrum.ext hq
  have hloc := congrArg
    (fun (z : PrimeSpectrum S) ↦ Module.finrank K (Localization.AtPrime z.asIdeal)) hxy
  exact hloc.symm.trans ((finrank_atPrime_fibre_comp (K := K) p q').trans
    (congrArg (fun n ↦ Module.finrank K (Localization.AtPrime p) * n) hd))

end WeilConjectures.Etale.TraceFlat
end

end
