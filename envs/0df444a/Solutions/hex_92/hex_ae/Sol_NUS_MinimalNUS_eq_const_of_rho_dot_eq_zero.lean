-- Prove2me | solution 1 for NUS.MinimalNUS.eq_const_of_rho_dot_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:28:37.49942+00:00
-- url     : https://prove2.me/submissions/2ca251f3-4489-41c5-bd59-c33d91ab0a3c

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_17.hex_e6.Thm_NUS_sym2_surj
import Theorems.hex_f7.hex_25.Thm_NUS_MinimalNUS_rho_cast_dot
import Theorems.hex_36.hex_c3.Thm_NUS_multiset_pair_eq_pair


set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing) (x : Fin n → ℚ)
    (hx : ∀ t, (fun k => ((S.rho P t k : ℤ) : ℚ)) ⬝ᵥ x = 0) (i j : Fin n) : x i = x j := by
  by_contra hne
  -- pair sums are invariant along μ
  have hw : ∀ t, pairSum x (P.μ t) = pairSum x t := by
    intro t
    have h := hx t
    rw [S.rho_cast_dot P t x, sub_eq_zero] at h
    exact h.symm
  -- the argmax set M
  haveI hne' : Nonempty (Fin n) := ⟨i⟩
  have himg : (Finset.univ.image x).Nonempty :=
    Finset.univ_nonempty.image x
  set xmax := (Finset.univ.image x).max' himg with hxmax
  set M := Finset.univ.filter (fun k => x k = xmax) with hMdef
  have hle : ∀ k, x k ≤ xmax := fun k =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ k))
  have hmemM : ∀ k, k ∈ M ↔ x k = xmax := by
    intro k
    simp [hMdef]
  have hMne : M.Nonempty := by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp ((Finset.univ.image x).max'_mem himg)
    exact ⟨k, (hmemM k).mpr hk⟩
  -- μ-stability of pairs inside M
  have hstab : ∀ t : Sym2 (Fin n), (∀ k ∈ t, k ∈ M) → ∀ k ∈ P.μ t, k ∈ M := by
    intro t ht
    obtain ⟨i₀, j₀, rfl⟩ := sym2_surj t
    obtain ⟨i₁, j₁, h₁⟩ := sym2_surj (P.μ s(i₀, j₀))
    have hi₀ : x i₀ = xmax := (hmemM i₀).mp (ht i₀ (Sym2.mem_mk_left _ _))
    have hj₀ : x j₀ = xmax := (hmemM j₀).mp (ht j₀ (Sym2.mem_mk_right _ _))
    have hsum : x i₁ + x j₁ = x i₀ + x j₀ := by
      have := hw s(i₀, j₀)
      rw [h₁, pairSum_mk, pairSum_mk] at this
      exact this
    have hmax1 : x i₁ = xmax ∧ x j₁ = xmax := by
      constructor <;> [skip; skip] <;>
        · have h1 := hle i₁
          have h2 := hle j₁
          rw [hi₀, hj₀] at hsum
          linarith
    intro k hk
    rw [h₁] at hk
    rcases Sym2.mem_iff.mp hk with rfl | rfl
    · exact (hmemM k).mpr hmax1.1
    · exact (hmemM k).mpr hmax1.2
  -- M has at least two elements
  have hM2 : 2 ≤ M.card := by
    by_contra hlt
    obtain ⟨i₁, hMi₁⟩ := Finset.card_eq_one.mp
      (le_antisymm (by omega) (Finset.card_pos.mpr hMne))
    have hmem : ∀ k ∈ s(i₁, i₁), k ∈ M := by
      intro k hk
      rcases Sym2.mem_iff.mp hk with rfl | rfl <;> simp [hMi₁]
    have hin := hstab s(i₁, i₁) hmem
    obtain ⟨c, d, hcd⟩ := sym2_surj (P.μ s(i₁, i₁))
    have hc : c ∈ M := hin c (by rw [hcd]; exact Sym2.mem_mk_left _ _)
    have hd : d ∈ M := hin d (by rw [hcd]; exact Sym2.mem_mk_right _ _)
    rw [hMi₁, Finset.mem_singleton] at hc hd
    exact P.ne s(i₁, i₁) (by rw [hcd, hc, hd])
  -- M is proper
  have hMuniv : M ≠ Finset.univ := by
    intro hEq
    apply hne
    have hi : x i = xmax := (hmemM i).mp (hEq ▸ Finset.mem_univ i)
    have hj : x j = xmax := (hmemM j).mp (hEq ▸ Finset.mem_univ j)
    rw [hi, hj]
  -- the sub-example on the argmax indices
  set B := M.map S.a with hBdef
  have hBcard : 2 ≤ B.card := by rw [hBdef, Finset.card_map]; exact hM2
  have hBsub : B ⊂ S.carrier :=
    Finset.map_ssubset_map.mpr (Finset.ssubset_univ_iff.mpr hMuniv)
  have hBnus : HasNoUniqueSum B := by
    rintro tm ⟨hcard2, hmem2⟩
    obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp hcard2
    obtain ⟨i₀, hi₀M, hi₀⟩ := Finset.mem_map.mp (hmem2 c (by simp))
    obtain ⟨j₀, hj₀M, hj₀⟩ := Finset.mem_map.mp (hmem2 d (by simp))
    obtain ⟨i₁, j₁, h₁⟩ := sym2_surj (P.μ s(i₀, j₀))
    have hin : ∀ k ∈ P.μ s(i₀, j₀), k ∈ M := by
      apply hstab
      intro k hk
      rcases Sym2.mem_iff.mp hk with rfl | rfl
      exacts [hi₀M, hj₀M]
    have hi₁M : i₁ ∈ M := hin i₁ (by rw [h₁]; exact Sym2.mem_mk_left _ _)
    have hj₁M : j₁ ∈ M := hin j₁ (by rw [h₁]; exact Sym2.mem_mk_right _ _)
    refine ⟨{S.a i₁, S.a j₁}, ⟨by simp, ?_⟩, ?_, ?_⟩
    · intro z hz
      rcases (by simpa using hz : z = S.a i₁ ∨ z = S.a j₁) with rfl | rfl
      exacts [Finset.mem_map_of_mem _ hi₁M, Finset.mem_map_of_mem _ hj₁M]
    · -- distinctness, from `μ t ≠ t` and injectivity of the enumeration
      intro hEqm
      apply P.ne s(i₀, j₀)
      rw [h₁]
      rw [← hi₀, ← hj₀, multiset_pair_eq_pair] at hEqm
      rcases hEqm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [S.a.injective h1, S.a.injective h2]
      · rw [S.a.injective h1, S.a.injective h2]
        exact Sym2.eq_swap
    · -- equal sums, from μ preserving the fibers of σ
      have hfix := P.sumMap_fix s(i₀, j₀)
      rw [h₁, sumMap_mk, sumMap_mk] at hfix
      simpa [← hi₀, ← hj₀] using hfix
  exact S.minimal B hBsub hBcard hBnus
end NUS.MinimalNUS
