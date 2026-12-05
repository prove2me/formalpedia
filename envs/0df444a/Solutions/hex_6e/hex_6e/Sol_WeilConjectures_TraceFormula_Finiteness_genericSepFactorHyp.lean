-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:26.705686+00:00
-- url     : https://prove2.me/submissions/e97432e1-de5e-4069-abaf-8243c7c2d820

import Mathlib
import Definitions.hex_1a.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessFiniteSep
import Theorems.hex_ca.hex_1c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_formallyEtale_away_of_fibre
import Theorems.hex_05.hex_78.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isEtaleAt_adjoinPow
import Theorems.hex_82.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_isField_atPrime_of_minimal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

/-- Finite algebras factor generically as separable followed by purely inseparable -/
theorem _root_.solution : GenericSepFactorHyp.{u} := by
  intro R B _ _ _ _ _ _ _ p hp
  have : p.IsPrime := hp.1.1
  obtain ⟨n, hn⟩ := exists_isEtaleAt_adjoinPow (R := R) (B := B) p hp
  let K := Localization.AtPrime p
  let _ : Field K := (isField_atPrime_of_minimal p hp).toField
  set q := ringExpChar K with hq
  set C0 := adjoinPow (R := R) B q n with hC0
  have : Module.Finite R C0 := Module.Finite.of_injective C0.val.toLinearMap Subtype.val_injective
  have : Algebra.FinitePresentation R C0 := Algebra.FinitePresentation.of_finiteType.mp inferInstance

  obtain ⟨t, ht, htq⟩ : ∃ t ∉ p, (q.Prime ∧ t * (q : R) = 0) ∨ q = 1 := by
    rcases expChar_is_prime_or_one K q with hprime | h1
    · have hc : ringChar K = q := by
        have h2 := hprime.two_le
        have hdef : q = max (ringChar K) 1 := rfl
        omega
      have hqK : algebraMap R K (q : R) = 0 := by
        rw [map_natCast, ← hc]
        exact ringChar.Nat.cast_ringChar
      obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl K _).1 hqK
      exact ⟨m, hm, .inl ⟨hprime, hm0⟩⟩
    · exact ⟨1, fun h ↦ (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), .inr h1⟩
  obtain ⟨s, hs, hfe, hst⟩ := exists_formallyEtale_away_of_fibre (C := C0) p hn t ht
  refine ⟨s, hs, CommRingCat.of (Localization.Away s ⊗[R] C0),
    CommRingCat.ofHom (algebraMap (Localization.Away s) (Localization.Away s ⊗[R] C0)),
    CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R (Localization.Away s))
      C0.val).toRingHom, ?_, ?_, ?_, ?_⟩
  · exact RingHom.finite_algebraMap.2 inferInstance
  · have : Algebra.FormallyEtale R (Localization.Away s ⊗[R] C0) :=
      formallyEtale_tensor_of_away s hfe
    have : Algebra.FormallyEtale (Localization.Away s) (Localization.Away s ⊗[R] C0) :=
      Algebra.FormallyEtale.of_restrictScalars (R := R)
    exact RingHom.etale_algebraMap.2 ⟨inferInstance,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  · have hinj := injective_map_val C0 s
    have hcomp : ((Algebra.TensorProduct.map (AlgHom.id R (Localization.Away s))
        C0.val).toRingHom).comp (algebraMap (Localization.Away s) (Localization.Away s ⊗[R] C0)) =
        algebraMap (Localization.Away s) (Localization.Away s ⊗[R] B) := by
      ext x
      simp [Algebra.TensorProduct.algebraMap_apply]
    have hfin : ((Algebra.TensorProduct.map (AlgHom.id R (Localization.Away s))
        C0.val).toRingHom).Finite :=
      RingHom.Finite.of_comp_finite (f := algebraMap (Localization.Away s) _)
        (by rw [hcomp]; exact RingHom.finite_algebraMap.2 inferInstance)
    rcases htq with ⟨hprime, htq⟩ | h1
    · right
      have hq0 : (q : Localization.Away s) = 0 := natCast_eq_zero_away htq hst
      refine ⟨hfin, hinj, q, hprime, ?_, fun d ↦ ⟨n, pow_mem_range_map s q n (.inr ⟨hprime, hq0⟩) d⟩⟩
      change ((q : ℕ) : Localization.Away s ⊗[R] C0) = 0
      rw [← map_natCast (algebraMap (Localization.Away s) (Localization.Away s ⊗[R] C0)), hq0,
        map_zero]
    · left
      refine ⟨hinj, fun d ↦ ?_⟩
      obtain ⟨y, hy⟩ := pow_mem_range_map s q n (.inl h1) d
      have hd : d ^ q ^ n = d := by rw [h1, one_pow, pow_one]
      exact ⟨y, hy.trans hd⟩
  · ext x
    simp [Algebra.TensorProduct.algebraMap_apply]

end WeilConjectures.TraceFormula.Finiteness
end

end
