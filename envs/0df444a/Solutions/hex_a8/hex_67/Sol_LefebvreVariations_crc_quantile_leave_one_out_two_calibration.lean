-- Prove2me | solution 1 for LefebvreVariations.crc_quantile_leave_one_out_two_calibration
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:04:33.595124+00:00
-- url     : https://prove2.me/submissions/f9b75a3d-aa4c-4170-8497-81e93d4011f4

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

set_option autoImplicit false

open ConformalRiskControl

theorem solution (α β : ℝ) (hβ : β ≤ 1) (L : Fin 3 → ℝ → ℝ)
    (hanti : ∀ i, AntitoneOn (L i) ({0, 1, 2, 3} : Set ℝ))
    (hend : ∀ i, L i 3 ≤ α) :
    (((Finset.univ : Finset (Fin 3)).filter fun i : Fin 3 =>
        α < L i (lhatQuantile ({0, 1, 2, 3} : Set ℝ) α β (fun j : Fin 2 => L (i.succAbove j)))).card : ℝ)
      ≤ 3 * (1 - β) := by
  classical
  set Λ : Set ℝ := {0, 1, 2, 3} with hΛ
  set ind : Fin 3 → ℝ → ℝ := fun i x => if α < L i x then 1 else 0 with hind
  have hΛf : Λ.Finite := Set.toFinite _
  have h3 : (3 : ℝ) ∈ Λ := by simp [hΛ]
  have ind_le : ∀ i x, ind i x ≤ 1 := fun i x => by simp only [hind]; split_ifs <;> norm_num
  have ind_anti : ∀ i, ∀ x ∈ Λ, ∀ y ∈ Λ, x ≤ y → ind i y ≤ ind i x := by
    intro i x hx y hy hxy
    have := hanti i hx hy hxy
    simp only [hind]
    split_ifs <;> linarith
  set S : Set ℝ := {x ∈ Λ | ∑ j, ind j x ≤ 3 * (1 - β)} with hS
  have hSf : S.Finite := hΛf.subset (fun x hx => hx.1)
  have hSne : S.Nonempty := ⟨3, h3, by
    have : ∀ j, ind j 3 = 0 := fun j => by simp only [hind]; rw [if_neg (not_lt.mpr (hend j))]
    simp only [this, Finset.sum_const_zero]; linarith⟩
  set l' := sInf S with hl'
  have hl'S : l' ∈ S := hSne.csInf_mem hSf
  have hl'Λ : l' ∈ Λ := hl'S.1
  have key : ∀ i : Fin 3,
      ind i (lhatQuantile Λ α β (fun j : Fin 2 => L (i.succAbove j))) ≤ ind i l' := by
    intro i
    set Si : Set ℝ := {x ∈ Λ | 1 / (((2 : ℕ) : ℝ) + 1) * ∑ j : Fin 2,
      (if α < L (i.succAbove j) x then (1 : ℝ) else 0) + 1 / (((2 : ℕ) : ℝ) + 1) ≤ 1 - β} with hSi
    have hSiS : Si ⊆ S := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hc := hx.2
      simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hc
      have hB := ind_le i x
      have hsum : ∑ j, ind j x = ind i x + ∑ j : Fin 2, ind (i.succAbove j) x := Fin.sum_univ_succAbove _ i
      rw [hsum, Fin.sum_univ_two]
      simp only [hind] at hB ⊢
      linarith
    have hmem : lhatQuantile Λ α β (fun j : Fin 2 => L (i.succAbove j)) ∈ Λ ∧
        l' ≤ lhatQuantile Λ α β (fun j : Fin 2 => L (i.succAbove j)) := by
      unfold lhatQuantile infOrMax
      split_ifs with hne
      · have hSif : Si.Finite := hΛf.subset (fun x hx => hx.1)
        have hin : sInf Si ∈ Si := hne.csInf_mem hSif
        exact ⟨hin.1, csInf_le_csInf hSf.bddBelow hne hSiS⟩
      · exact ⟨Set.Nonempty.csSup_mem ⟨3, h3⟩ hΛf, le_csSup hΛf.bddAbove hl'Λ⟩
    exact ind_anti i l' hl'Λ _ hmem.1 hmem.2
  rw [Finset.natCast_card_filter]
  calc ∑ i : Fin 3, (if α < L i (lhatQuantile Λ α β (fun j : Fin 2 => L (i.succAbove j))) then (1 : ℝ) else 0)
      = ∑ i : Fin 3, ind i (lhatQuantile Λ α β (fun j : Fin 2 => L (i.succAbove j))) := rfl
    _ ≤ ∑ i : Fin 3, ind i l' := Finset.sum_le_sum (fun i _ => key i)
    _ ≤ 3 * (1 - β) := hl'S.2
