-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.good_part_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:16:34.904506+00:00
-- url     : https://prove2.me/submissions/77ebe340-148a-49f2-a8ca-30bdc1b7992a

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_36.hex_3b.Thm_Formalism_CohomologicalDescent_Symmetrization_coefficient_operators_hold
import Theorems.hex_22.hex_7f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_good_part_abstract_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem toSym_single_aux {kk ι MM : Type} [CommRing kk] [AddCommGroup MM] [Module kk MM]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (g : Fin n → ι) (u : MM) :
    toSym kk (Pi.single g u : (Fin n → ι) → MM) = Pi.single (cont g) u := by
  funext m
  simp only [toSym, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  by_cases h : cont g = m
  · subst h; rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hg; simp at hg
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, Ne.symm h]
    · intro b hb; simp at hb; have : b ≠ g := by rintro rfl; exact h hb
      simp [Pi.single_apply, this]
theorem solution : GoodPart := by
  intro K R P M I _ _ _ _ _ _ _ _ EM hEM n Mt χ heig htop w good hgood
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := coefficient_operators_hold K K R P M EM hEM n
  choose rep hrep using fun m : Sym (R × P) n => cont_surj_aux m
  have hsurj : ∀ y : Sym (R × P) n → M, toSym K (∑ m, Pi.single (rep m) (y m) : Tens R P M n) = y := by
    intro y; rw [map_sum]; simp_rw [toSym_single_aux, hrep]; exact Finset.univ_sum_single y
  have heig' : ∀ τ a, ∀ m ∈ Mt τ, c a m = χ τ a • m := by
    intro τ a m hm
    rw [← hsurj m] at hm ⊢
    rw [hc1, heig τ a _ hm]
  have habs := good_part_abstract_holds K (Sym (R × P) n → M) I n c Mt χ heig' htop w
  have hev : ∀ τ, (X ^ n + ∑ a : Fin n, C (χ τ a) * X ^ a.val : K[X]).eval w =
      w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val := by
    intro τ; simp [eval_finset_sum]
  refine ⟨fun z => ?_, fun hne y hy => ?_⟩
  · rw [hc3]
    have hmem : (w ^ n • (1 : Module.End K (Sym (R × P) n → M)) + ∑ a : Fin n, w ^ a.val • c a) (toSym K z) ∈
        LinearMap.range (w ^ n • (1 : Module.End K (Sym (R × P) n → M)) + ∑ a : Fin n, w ^ a.val • c a) :=
      LinearMap.mem_range_self _ _
    rw [habs] at hmem
    have hle : (⨆ τ ∈ {τ : I | w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val ≠ 0}, Mt τ) ≤ ⨆ τ ∈ good, Mt τ := by
      refine biSup_mono (fun τ hτ => ?_)
      by_contra h
      exact hτ (by rw [← hev]; exact hgood τ h)
    exact hle hmem
  · have hmem : y ∈ LinearMap.range (w ^ n • (1 : Module.End K (Sym (R × P) n → M)) + ∑ a : Fin n, w ^ a.val • c a) := by
      rw [habs]
      have hle : (⨆ τ ∈ good, Mt τ) ≤ ⨆ τ ∈ {τ : I | w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val ≠ 0}, Mt τ := by
        refine biSup_mono (fun τ hτ => ?_)
        show _ ≠ 0
        rw [← hev]; exact hne τ hτ
      exact hle hy
    obtain ⟨y0, rfl⟩ := hmem
    exact ⟨∑ m, Pi.single (rep m) (y0 m), by rw [hc3, hsurj]⟩

