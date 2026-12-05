-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.APCauchy.quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:16.838237+00:00
-- url     : https://prove2.me/submissions/a15e4e54-273e-47c3-8fbe-19f14c3e41db

import Mathlib
import Definitions.hex_32.hex_9a.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.APCauchy.quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open MvPolynomial IsLocalRing

namespace WeilConjectures.ArtinApprox

universe u v w

section Quotient

variable {A : Type u} [CommRing A]

/-- Cauchy approximation passes to quotients -/
theorem _root_.solution [IsNoetherianRing A] {I : Ideal A} (h : APCauchy I) (J : Ideal A) :
    APCauchy (I.map (Ideal.Quotient.mk J)) := by
  classical
  set π := Ideal.Quotient.mk J with hπ_def
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hpow : ∀ k, (I.map π) ^ k = (I ^ k).map π := fun k ↦ (Ideal.map_pow _ _ _).symm
  intro N r fbar zbar hz hf c

  choose f hfmap using fun i ↦ MvPolynomial.map_surjective π hπ (fbar i)

  choose w₀ hw₀ using fun j ↦ hπ (zbar 0 j)
  have hd : ∀ k j, ∃ d ∈ I ^ k, π d = zbar (k + 1) j - zbar k j := fun k j ↦ by
    have := hz k j
    rw [hpow] at this
    exact (Ideal.mem_map_iff_of_surjective π hπ).mp this
  choose d hdI hdπ using hd
  let w : ℕ → Fin N → A := seqOfIncr w₀ d
  have hwπ : ∀ k j, π (w k j) = zbar k j := by
    intro k
    induction k with
    | zero => exact hw₀
    | succ k ih => intro j; simp [w, ih, hdπ]
  have hwI : ∀ k j, w (k + 1) j - w k j ∈ I ^ k := fun k j ↦ by
    simpa [w] using hdI k j

  have hsplit : ∀ k i, ∃ u ∈ I ^ k, ∃ t ∈ J, u + t = aeval (w k) (f i) := fun k i ↦ by
    have h1 : π (aeval (w k) (f i)) ∈ (I ^ k).map π := by
      rw [map_aeval_eq, hfmap, ← hpow]
      have : (π ∘ w k) = zbar k := funext (hwπ k)
      rw [this]
      exact hf k i
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hπ,
      show Ideal.comap π ⊥ = J from by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]] at h1
    exact Submodule.mem_sup.mp h1
  choose u hu t ht hut using hsplit

  obtain ⟨s, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  have haJ : Ideal.span (Set.range a) = J := ha
  obtain ⟨k₀, hk₀⟩ := exists_artinRees_coeffs I a
  have hΔ : ∀ k i, t (k + 1) i - t k i ∈ I ^ k ⊓ J := fun k i ↦ by
    refine ⟨?_, sub_mem (ht _ _) (ht _ _)⟩
    have he : t (k + 1) i - t k i = (aeval (w (k + 1)) (f i) - aeval (w k) (f i)) -
        (u (k + 1) i - u k i) := by
      rw [← hut, ← hut]; ring
    rw [he]
    exact sub_mem (aeval_sub_mem (fun j ↦ hwI k j) _)
      (sub_mem (Ideal.pow_le_pow_right (Nat.le_succ k) (hu _ _)) (hu _ _))
  have hδ : ∀ k i, ∃ δ : Fin s → A, k₀ ≤ k →
      (∀ l, δ l ∈ I ^ (k - k₀)) ∧ ∑ l, δ l * a l = t (k + 1) i - t k i := fun k i ↦ by
    by_cases hk : k₀ ≤ k
    · obtain ⟨δ, h1, h2⟩ := hk₀ k hk _ (hΔ k i).1 (haJ ▸ (hΔ k i).2)
      exact ⟨δ, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose δ hδ using hδ
  have hv₀ : ∀ i, ∃ v : Fin s → A, ∑ l, v l * a l = t k₀ i := fun i ↦ by
    have := ht k₀ i
    rw [← haJ] at this
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp this
    exact ⟨v, by simpa [smul_eq_mul] using hv⟩
  choose v₀ hv₀ using hv₀
  let v : ℕ → Fin r → Fin s → A := seqOfIncr v₀ fun m ↦ δ (m + k₀)
  have hvt : ∀ m i, ∑ l, v m i l * a l = t (m + k₀) i := by
    intro m
    induction m with
    | zero => simpa [v] using hv₀
    | succ m ih =>
      intro i
      have h2 := (hδ (m + k₀) i (Nat.le_add_left _ _)).2
      simp only [v, seqOfIncr_succ, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ih ⊢
      rw [ih, h2, show m + 1 + k₀ = m + k₀ + 1 by omega]
      ring
  have hvI : ∀ m i l, v (m + 1) i l - v m i l ∈ I ^ m := fun m i l ↦ by
    have := (hδ (m + k₀) i (Nat.le_add_left _ _)).1 l
    rw [Nat.add_sub_cancel] at this
    simpa [v] using this

  let F : Fin r → MvPolynomial (Fin N ⊕ (Fin r × Fin s)) A := fun i ↦
    rename Sum.inl (f i) - ∑ l, C (a l) * X (Sum.inr (i, l))
  have hF : ∀ (Y : Fin N ⊕ (Fin r × Fin s) → A) (i : Fin r),
      aeval Y (F i) = aeval (Y ∘ Sum.inl) (f i) - ∑ l, a l * Y (Sum.inr (i, l)) := by
    intro Y i
    simp only [F, map_sub, map_sum, map_mul, aeval_rename, aeval_C, aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
  let Z : ℕ → Fin N ⊕ (Fin r × Fin s) → A := fun m ↦
    Sum.elim (w (m + k₀)) fun p ↦ v m p.1 p.2
  have hZ : ∀ m j, Z (m + 1) j - Z m j ∈ I ^ m := by
    intro m j
    rcases j with j | ⟨i, l⟩
    · simp only [Z, Sum.elim_inl]
      rw [show m + 1 + k₀ = m + k₀ + 1 by omega]
      exact Ideal.pow_le_pow_right (Nat.le_add_right _ _) (hwI _ j)
    · simpa [Z] using hvI m i l
  have hFZ : ∀ m i, aeval (Z m) (F i) ∈ I ^ m := by
    intro m i
    rw [hF]
    have h1 : Z m ∘ Sum.inl = w (m + k₀) := rfl
    have h2 : ∑ l, a l * Z m (Sum.inr (i, l)) = t (m + k₀) i := by
      rw [← hvt]; simp only [Z, Sum.elim_inr]; congr 1; funext l; ring
    rw [h1, h2, ← hut, add_sub_cancel_right]
    exact Ideal.pow_le_pow_right (Nat.le_add_right _ _) (hu _ _)
  obtain ⟨Y, hY, hYc⟩ := h.exists F Z hZ hFZ c

  refine ⟨fun j ↦ π (Y (Sum.inl j)), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hJmem : aeval (Y ∘ Sum.inl) (f i) ∈ J := by
      have := hY i
      rw [hF, sub_eq_zero] at this
      rw [this, ← haJ]
      exact sum_mem fun l _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
    have := map_aeval_eq π (Y ∘ Sum.inl) (f i)
    rw [hfmap, Ideal.Quotient.eq_zero_iff_mem.mpr hJmem] at this
    exact this.symm
  · rw [← hwπ, ← map_sub, hpow]
    refine Ideal.mem_map_of_mem _ ?_
    have h1 : Y (Sum.inl j) - w (c + k₀) j ∈ I ^ c := hYc (Sum.inl j)
    have h2 : w (c + k₀) j - w c j ∈ I ^ c :=
      sub_mem_pow_of_le (I := I) (z := fun k ↦ w k j) (fun k ↦ hwI k j) (Nat.le_add_right _ _)
    rw [show Y (Sum.inl j) - w c j = (Y (Sum.inl j) - w (c + k₀) j) + (w (c + k₀) j - w c j)
      by ring]
    exact add_mem h1 h2

end Quotient

end WeilConjectures.ArtinApprox
end

end
