-- Prove2me | solution 1 for GlobalTheory.ShFam.HorIso.multiplier_congr
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:37:17.269608+00:00
-- url     : https://prove2.me/submissions/a2d33a1a-2656-489a-9d63-a5f61a64419f

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso
variable {R L J : Type} [CommRing R] [AddCommGroup L] [Module R L] [Fintype J] [DecidableEq J]
theorem _root_.solution [IsDedekindDomain R] (F : MultilinearMap R (fun _ : J => L) R) (I : Ideal R) (g : L → L)
    (hg : ∀ v, g v - v ∈ I • (⊤ : Submodule R L)) (v₀ : J → L) (h₀ : F v₀ ≠ 0) (c D : R)
    (h : ∀ v : J → L, c * F (fun j => g (v j)) = D * F v) : ∃ i ∈ I, D = c * (1 + i) := by
  classical
  have key : ∀ (w v : J → L), (∀ j, w j ∈ I • (⊤ : Submodule R L)) →
      F (w + v) - F v ∈ I * Ideal.span (Set.range F) := by
    intro w v hw
    have key0 : ∀ (x : J → L) (j : J), x j ∈ I • (⊤ : Submodule R L) →
        F x ∈ I * Ideal.span (Set.range F) := by
      intro x j hx
      have h : ∀ y ∈ I • (⊤ : Submodule R L),
          F (Function.update x j y) ∈ I * Ideal.span (Set.range F) := by
        intro y hy
        refine Submodule.smul_induction_on (p := fun y => F (Function.update x j y) ∈ I * Ideal.span (Set.range F)) hy ?_ ?_
        · intro a ha l _
          rw [F.map_update_smul, smul_eq_mul]
          exact Ideal.mul_mem_mul ha (Ideal.subset_span ⟨_, rfl⟩)
        · intro y z hy hz
          rw [F.map_update_add]; exact add_mem hy hz
      simpa using h (x j) hx
    rw [F.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset J))]
    simp only [Finset.piecewise_empty, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun s hs => ?_
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hs)
    exact key0 _ j (by rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hw j)
  have hle : Ideal.span {D - c} * Ideal.span (Set.range F) ≤
      Ideal.span {c} * (I * Ideal.span (Set.range F)) := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, rfl⟩
      have h1 := key (fun j => g (v j) - v j) v (fun j => hg (v j))
      have e : (fun j => g (v j) - v j) + v = fun j => g (v j) := by ext j; simp
      rw [e] at h1
      have e2 : (D - c) * F v = c * (F (fun j => g (v j)) - F v) := by rw [sub_mul, ← h v]; ring
      rw [e2]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) h1
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
    · intro a x _ hx; rw [smul_eq_mul, show (D - c) * (a * x) = a * ((D - c) * x) by ring]; exact Ideal.mul_mem_left _ a hx
  have hJ : Ideal.span (Set.range F) ≠ 0 := fun hb => h₀ (by
    have : F v₀ ∈ Ideal.span (Set.range F) := Ideal.subset_span ⟨v₀, rfl⟩
    rw [hb, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact this)
  have hdiv : Ideal.span {c} * I * Ideal.span (Set.range F) ∣ Ideal.span {D - c} * Ideal.span (Set.range F) := by
    rw [_root_.mul_assoc]; exact Ideal.dvd_iff_le.2 hle
  have hdiv2 := (mul_dvd_mul_iff_right hJ).1 hdiv
  have hmem : D - c ∈ Ideal.span {c} * I := (Ideal.dvd_iff_le.1 hdiv2) (Ideal.mem_span_singleton_self _)
  obtain ⟨i, hi, hci⟩ := Ideal.mem_span_singleton_mul.1 hmem
  exact ⟨i, hi, by rw [mul_add, mul_one, hci]; ring⟩
