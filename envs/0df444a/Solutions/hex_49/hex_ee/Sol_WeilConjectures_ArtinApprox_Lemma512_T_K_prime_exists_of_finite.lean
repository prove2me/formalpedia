-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.T_K_prime.exists_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:33.755159+00:00
-- url     : https://prove2.me/submissions/0d301e69-c573-4b59-a007-cba11698b9c7

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.T_K_prime.exists_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing

universe u

section Reindex

variable {K : Type u} [Field K]

/-- `T_K'` for finite index types -/
theorem _root_.solution {n : ℕ} (h : T_K' K n) (R : Subalgebra K (MvPowerSeries (Fin n) K))
    [HenselianLocalRing R] (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0)
    {ι ρ : Type*} [Finite ι] [Finite ρ] (F : ρ → MvPolynomial (Fin n ⊕ ι) K)
    (ŷ : ι → MvPowerSeries (Fin n) K)
    (hF : ∀ e, MvPolynomial.aeval (Sum.elim MvPowerSeries.X ŷ) (F e) = 0) (c : ℕ) :
    ∃ yt : ι → R,
      (∀ e, MvPolynomial.aeval (Sum.elim MvPowerSeries.X fun j ↦ (yt j : MvPowerSeries (Fin n) K))
        (F e) = 0) ∧
      ∀ j, (yt j : MvPowerSeries (Fin n) K) - ŷ j ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c := by
  obtain ⟨N, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨r, ⟨eρ⟩⟩ := Finite.exists_equiv_fin ρ
  let F' : Fin r → MvPolynomial (Fin n ⊕ Fin N) K :=
    fun k ↦ MvPolynomial.rename (Sum.map id eι) (F (eρ.symm k))
  have hcomp : ∀ (z : Fin N → MvPowerSeries (Fin n) K),
      (Sum.elim MvPowerSeries.X z) ∘ Sum.map id eι = Sum.elim MvPowerSeries.X (z ∘ eι) := by
    intro z; funext v; cases v <;> rfl
  have hF' : ∀ k, MvPolynomial.aeval (Sum.elim MvPowerSeries.X (ŷ ∘ eι.symm)) (F' k) = 0 := by
    intro k
    simp only [F', MvPolynomial.aeval_rename, hcomp]
    simpa [Function.comp_def] using hF (eρ.symm k)
  obtain ⟨yt, hyt, hc⟩ := h R hX hmax N r F' (ŷ ∘ eι.symm) hF' c
  refine ⟨yt ∘ eι, fun e ↦ ?_, fun j ↦ ?_⟩
  · have := hyt (eρ e)
    simp only [F', MvPolynomial.aeval_rename, hcomp, Equiv.symm_apply_apply] at this
    simpa [Function.comp_def] using this
  · simpa using hc (eι j)

end Reindex

end WeilConjectures.ArtinApprox.Lemma512
end

end
