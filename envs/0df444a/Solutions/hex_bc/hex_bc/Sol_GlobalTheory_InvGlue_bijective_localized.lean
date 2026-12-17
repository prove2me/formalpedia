-- Prove2me | solution 1 for GlobalTheory.InvGlue.bijective_localized
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:03:05.912626+00:00
-- url     : https://prove2.me/submissions/d624b798-ec81-4a54-845a-d9714c48db58

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

theorem solution {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (r : A) (m : M)
    (hsurj : ∀ x : M, ∃ (n : ℕ) (a : A), r ^ n • x = a • m)
    (hinj : ∀ a : A, a • m = 0 → ∃ n : ℕ, r ^ n * a = 0) :
    Function.Bijective (LinearMap.toSpanSingleton (Localization.Away r)
      (LocalizedModule (Submonoid.powers r) M) (LocalizedModule.mk m 1)) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Localization.induction_on with
    | H y =>
      obtain ⟨a, s⟩ := y
      rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk,
        ← LocalizedModule.zero_mk (1 : Submonoid.powers r), LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      obtain ⟨_, N, rfl⟩ := u
      simp only [smul_zero, Submonoid.smul_def, one_smul] at hu
      have h1 : (r ^ N * a) • m = 0 := by rw [mul_smul]; exact hu
      obtain ⟨n, hn⟩ := hinj _ h1
      show Localization.mk a s = 0
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
      refine ⟨⟨r ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers r) n⟩ *
        ⟨r ^ N, Submonoid.pow_mem _ (Submonoid.mem_powers r) N⟩, ?_⟩
      rw [Submonoid.coe_mul, _root_.mul_assoc]
      exact hn
  · intro y
    induction y using LocalizedModule.induction_on with
    | h x s =>
      obtain ⟨n, a, h⟩ := hsurj x
      refine ⟨Localization.mk a (⟨r ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers r) n⟩ * s), ?_⟩
      rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, _root_.mul_one, ← h]
      exact LocalizedModule.mk_cancel_common_left ⟨r ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers r) n⟩ s x
