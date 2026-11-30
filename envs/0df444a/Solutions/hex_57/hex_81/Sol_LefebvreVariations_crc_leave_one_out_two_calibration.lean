-- Prove2me | solution 1 for LefebvreVariations.crc_leave_one_out_two_calibration
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T01:16:52.494999+00:00
-- url     : https://prove2.me/submissions/f8b944e9-23c2-4c59-ae5f-b558d358e7aa

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

set_option autoImplicit false

open ConformalRiskControl

theorem solution (B α : ℝ) (L : Fin 3 → ℝ → ℝ)
    (hanti : ∀ i, AntitoneOn (L i) ({0, 1, 2, 3} : Set ℝ))
    (hbd : ∀ i, ∀ x ∈ ({0, 1, 2, 3} : Set ℝ), L i x ≤ B)
    (hend : ∀ i, L i 3 ≤ α) :
    ∑ i : Fin 3, L i (lhat ({0, 1, 2, 3} : Set ℝ) B α (fun j : Fin 2 => L (i.succAbove j)))
      ≤ 3 * α := by
  set Λ : Set ℝ := {0, 1, 2, 3} with hΛ
  have hΛf : Λ.Finite := Set.toFinite _
  have h3 : (3 : ℝ) ∈ Λ := by simp [hΛ]
  set S : Set ℝ := {x ∈ Λ | ∑ j, L j x ≤ 3 * α} with hS
  have hSsub : S ⊆ Λ := fun x hx => hx.1
  have hSf : S.Finite := hΛf.subset hSsub
  have hSne : S.Nonempty := ⟨3, h3, by
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hend j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this⟩
  set l' := sInf S with hl'
  have hl'S : l' ∈ S := hSne.csInf_mem hSf
  have hl'Λ : l' ∈ Λ := hl'S.1
  have key : ∀ i : Fin 3, L i (lhat Λ B α (fun j : Fin 2 => L (i.succAbove j))) ≤ L i l' := by
    intro i
    set Si : Set ℝ := {x ∈ Λ | ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1) *
      empRisk (fun j : Fin 2 => L (i.succAbove j)) x + B / ((2 : ℕ) + 1) ≤ α} with hSi
    have hSiS : Si ⊆ S := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hc := hx.2
      simp only [empRisk, Fin.sum_univ_two, Nat.cast_ofNat] at hc
      have hB := hbd i x hx.1
      have hsum : ∑ j, L j x = L i x + ∑ j : Fin 2, L (i.succAbove j) x := Fin.sum_univ_succAbove _ i
      rw [hsum, Fin.sum_univ_two]
      linarith
    have hmem : lhat Λ B α (fun j : Fin 2 => L (i.succAbove j)) ∈ Λ ∧
        l' ≤ lhat Λ B α (fun j : Fin 2 => L (i.succAbove j)) := by
      unfold lhat infOrMax
      split_ifs with hne
      · have hSif : Si.Finite := hΛf.subset (fun x hx => hx.1)
        have hin : sInf Si ∈ Si := hne.csInf_mem hSif
        exact ⟨hin.1, csInf_le_csInf hSf.bddBelow hne hSiS⟩
      · exact ⟨Set.Nonempty.csSup_mem ⟨3, h3⟩ hΛf, le_csSup hΛf.bddAbove hl'Λ⟩
    exact hanti i hl'Λ hmem.1 hmem.2
  calc ∑ i : Fin 3, L i (lhat Λ B α (fun j : Fin 2 => L (i.succAbove j)))
      ≤ ∑ i : Fin 3, L i l' := Finset.sum_le_sum (fun i _ => key i)
    _ ≤ 3 * α := hl'S.2
