-- Prove2me | solution 1 for MoriSovereignty.theorem_3_constrained_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:06:08.749484+00:00
-- url     : https://prove2.me/submissions/89080a9f-a208-48d2-8051-f9063143f9d8

import Mathlib
import Definitions.hex_ed.hex_e8.Def_MoriSovereignty_Constrained
import Theorems.hex_db.hex_9c.Thm_MoriSovereignty_proposition_3_sovereignty_on_constrained

open MoriSovereignty

theorem solution {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)] (Y : Set (∀ j, X j)) (hY : IsConnected Y)
    (r0 : Pref Y) (u0 : Y → ℝ) (h0 : IsVNMIndex r0 u0)
    (r : ι → Pref Y) (u : ι → Y → ℝ) (hr : ∀ i, IsVNMIndex (r i) (u i))
    (hMI : ∀ i, MutualIndepOn Y (r i) i)
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecompOn Y (u i) i (uii i) (uio i)) :
    SovereignOn Y r0 r ↔ IsPosLinCombOn Y u0 uii := by
  classical
  have P3 := proposition_3_sovereignty_on_constrained Y r0 u0 h0 r u hr hMI uii uio hdec
  constructor
  · intro hsov
    choose b hb u0o hu0 using P3.mp hsov
    let F : Y → ℝ := fun y => u0 y - ∑ i, b i * uii i (y.1 i)
    have hstep : ∀ x y : Y, OneStep Y x y → F x = F y := by
      rintro x y ⟨j, hj⟩
      have e1 := hu0 j x
      have e2 := hu0 j y
      rw [hj] at e1
      have hsum : ∑ i, b i * uii i (x.1 i) - ∑ i, b i * uii i (y.1 i) =
          b j * uii j (x.1 j) - b j * uii j (y.1 j) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro i _ hij
          have h' := congrFun hj ⟨i, hij⟩
          simp only [projOthers] at h'
          rw [h']
          ring
        · simp
      simp only [F]
      linarith
    have hconst : ∀ x y : Y, F x = F y := by
      intro x y
      induction hY x y with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)
    by_cases hne : Nonempty Y
    · obtain ⟨y0⟩ := hne
      refine ⟨F y0, b, hb, fun y => ?_⟩
      have := hconst y y0
      simp only [F] at this
      linarith
    · refine ⟨0, fun _ => 1, fun _ => one_pos, fun y => (hne ⟨y⟩).elim⟩
  · rintro ⟨c, b, hb, hu0⟩
    apply P3.mpr
    intro i
    refine ⟨b i, hb i, fun o => c + ∑ j : {j // j ≠ i}, b j * uii j (o j), fun y => ?_⟩
    rw [hu0 y, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [projOthers]
    ring
