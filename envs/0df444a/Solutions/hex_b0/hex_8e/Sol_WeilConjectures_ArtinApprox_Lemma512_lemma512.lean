-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.lemma512
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:19.767055+00:00
-- url     : https://prove2.me/submissions/e3f03b0d-c04e-4d03-b65e-672a91b1ca04

import Mathlib
import Definitions.hex_0e.hex_73.Def_WeilConjectures_ArtinApprox_FormalRegularHeavy
import Theorems.hex_2c.hex_19.Thm_WeilConjectures_ArtinApprox_Lemma512_lemma512_of_isXRegular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.lemma512`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

local notation "𝕏" => MvPowerSeries.X

/-- Artin's Lemma 5.12 -/
theorem _root_.solution {n : ℕ} (hT : T_K K n)
    (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [hR : HenselianLocalRing R]
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    {m r : ℕ} (g : MvPolynomial (Fin (n + 1) ⊕ Fin m) K)
    (f : Fin r → MvPolynomial (Fin (n + 1) ⊕ Fin m) K) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) K)
    (hg : MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ≠ 0)
    (hdvd : ∀ i, MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ∣ MvPolynomial.aeval (Sum.elim 𝕏 ŷ) (f i))
    (c : ℕ) :
    ∃ yt : Fin m → R,
      (∀ i, ∃ h : R,
        MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) (f i) =
          MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) g *
            (h : MvPowerSeries (Fin (n + 1)) K)) ∧
      ∀ j, (yt j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈
        Ideal.span (Set.range (𝕏 : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K)) ^ c := by
  obtain ⟨e, he, d, hreg⟩ := exists_shiftEquiv_isXRegular hg
  set T := shiftEquiv (R := K) e he with hT'
  have := henselianLocalRing_map he R
  have hX₁ := shiftEquiv_map_X_mem he hX
  have hmax₁ := mem_maximalIdeal_map_iff he R hmax
  have hreg₁ : IsXRegular (MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ T (ŷ j)) (shiftSys e 1 g)) d := by
    rw [← shiftEquiv_aeval_sumElim]; exact hreg
  have hdvd₁ : ∀ i, MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ T (ŷ j)) (shiftSys e 1 g) ∣
      MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ T (ŷ j)) (shiftSys e 1 (f i)) := by
    intro i
    rw [← shiftEquiv_aeval_sumElim, ← shiftEquiv_aeval_sumElim]
    exact map_dvd T (hdvd i)
  obtain ⟨yt₁, hyt₁, hc₁⟩ := lemma512_of_isXRegular hT (R.map T.toAlgHom) hX₁ hmax₁
    (shiftSys e 1 g) (fun i ↦ shiftSys e 1 (f i)) (fun j ↦ T (ŷ j)) hreg₁ hdvd₁ c
  have hmem : ∀ z : R.map T.toAlgHom, T.symm (z : MvPowerSeries (Fin (n + 1)) K) ∈ R := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hz
    simpa using ha
  have hTback : ∀ z : R.map T.toAlgHom,
      T (T.symm (z : MvPowerSeries (Fin (n + 1)) K)) = z := fun z ↦ T.apply_symm_apply _
  refine ⟨fun j ↦ ⟨_, hmem (yt₁ j)⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨h₁, hh₁⟩ := hyt₁ i
    refine ⟨⟨_, hmem h₁⟩, ?_⟩
    apply T.injective
    simp only [map_mul]
    rw [shiftEquiv_aeval_sumElim, shiftEquiv_aeval_sumElim]
    simp only [← hT', hTback]
    exact hh₁
  · rw [← shiftEquiv_mem_spanX_pow_iff he]
    simp only [map_sub, ← hT', hTback]
    exact hc₁ j

end WeilConjectures.ArtinApprox.Lemma512
end

end
