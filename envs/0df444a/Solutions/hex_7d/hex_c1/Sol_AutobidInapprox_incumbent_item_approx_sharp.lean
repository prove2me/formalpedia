-- Prove2me | solution 1 for AutobidInapprox.incumbent_item_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:10.865767+00:00
-- url     : https://prove2.me/submissions/c6680812-f5e8-4c3f-8c93-b1733eedbad1

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem iis_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem iis_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

noncomputable def iisV (ε M : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]]

noncomputable def iisI (ε M : ℝ) : Instance (Fin 3) (Fin 2) :=
  ⟨iisV ε M, M, fun _ => 0, fun _ _ => 0⟩

noncomputable def iism (ε M : ℝ) : Fin 3 → ℝ := ![M / (1 + ε), 1, M]

noncomputable def iisx (X : ℝ) : Fin 3 → Fin 2 → ℝ := ![![1, X], ![0, 1 - X], ![0, 0]]

theorem iis_bid (ε M : ℝ) (i : Fin 3) (j : Fin 2) :
    (iisI ε M).bid (iism ε M) i j = iism ε M i * iisV ε M i j := rfl

section
variable (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε ≤ M)
include hε hM

theorem iis_b00 : (iisI ε M).bid (iism ε M) 0 0 = M := by
  rw [iis_bid]; simp [iism, iisV]; field_simp

theorem iis_b01 : (iisI ε M).bid (iism ε M) 0 1 = 1 := by
  have : M ≠ 0 := by linarith
  rw [iis_bid]; simp [iism, iisV]; field_simp

theorem iis_b20 : (iisI ε M).bid (iism ε M) 2 0 = 1 := by
  have : M ≠ 0 := by linarith
  rw [iis_bid]; simp [iism, iisV, this]

theorem iis_ho00 : (iisI ε M).highestOther (iism ε M) 0 0 = 1 := by
  apply le_antisymm
  · apply iis_ho_le _ _ 0 0 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · rw [iis_bid]; simp [iism, iisV]
    · exact (iis_b20 ε M hε hM).le
  · have := iis_bid_le_ho (iisI ε M) (iism ε M) (i := (0 : Fin 3)) (i' := 2) (by decide) 0
    rwa [iis_b20 ε M hε hM] at this

theorem iis_ho01 : (iisI ε M).highestOther (iism ε M) 0 1 = 1 := by
  apply le_antisymm
  · apply iis_ho_le _ _ 0 1 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · rw [iis_bid]; simp [iism, iisV]
    · rw [iis_bid]; simp [iism, iisV]
  · have := iis_bid_le_ho (iisI ε M) (iism ε M) (i := (0 : Fin 3)) (i' := 1) (by decide) 1
    rw [iis_bid] at this; simpa [iism, iisV] using this

theorem iis_ho11 : (iisI ε M).highestOther (iism ε M) 1 1 = 1 := by
  apply le_antisymm
  · apply iis_ho_le _ _ 1 1 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact (iis_b01 ε M hε hM).le
    · exact absurd rfl hi'
    · rw [iis_bid]; simp [iism, iisV]
  · have := iis_bid_le_ho (iisI ε M) (iism ε M) (i := (1 : Fin 3)) (i' := 0) (by decide) 1
    rwa [iis_b01 ε M hε hM] at this
end

theorem iis_eq (ε β M X : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hM : 1 + ε ≤ M)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hkey : (1 - β) * (1 + X) = 1 + ε + X * ((1 + ε) / M)) :
    (iisI ε M).IsApproxEquilibrium β (iism ε M) (iisx X) := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have h00 := iis_ho00 ε M hε hM
  have h01 := iis_ho01 ε M hε hM
  have h11 := iis_ho11 ε M hε hM
  have b00 := iis_b00 ε M hε hM
  have b01 := iis_b01 ε M hε hM
  have b20 := iis_b20 ε M hε hM
  have hmE1 : 1 ≤ M / (1 + ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hmEM : M / (1 + ε) ≤ M := by rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [iism, iisI] <;> (try constructor) <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [iisx] <;> (try constructor) <;> linarith
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [iisx] at hx <;> fin_cases i'
    all_goals (simp only [iis_bid]; simp [iism, iisV])
    all_goals (try field_simp)
    all_goals nlinarith
  · intro j
    fin_cases j <;> simp [iisx, Fin.sum_univ_three]
  · intro i
    fin_cases i
    · show (1 - β) * ∑ j, iisx X 0 j * (iisI ε M).highestOther (iism ε M) 0 j ≤
        ∑ j, iisx X 0 j * (iisI ε M).val 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [iisx, iisI, iisV]
      linarith
    · show (1 - β) * ∑ j, iisx X 1 j * (iisI ε M).highestOther (iism ε M) 1 j ≤
        ∑ j, iisx X 1 j * (iisI ε M).val 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [iisx, iisI, iisV]
      nlinarith
    · simp [Fin.sum_univ_two, iisx]
  · intro i hi
    fin_cases i
    · show ∑ j, iisx X 0 j * (iisI ε M).val 0 j ≤
        (1 + β) * ∑ j, iisx X 0 j * (iisI ε M).highestOther (iism ε M) 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [iisx, iisI, iisV]
      nlinarith
    · show ∑ j, iisx X 1 j * (iisI ε M).val 1 j ≤
        (1 + β) * ∑ j, iisx X 1 j * (iisI ε M).highestOther (iism ε M) 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [iisx, iisI, iisV]
      nlinarith
    · exact absurd (by simp [iism, iisI]) hi

theorem solution (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hM : 1 + ε ≤ M)
    (hD : ε + β ≤ 1 - β - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = M ∧
      (1 - β - (1 + ε) / M) * x 0 1 = ε + β := by
  set D := 1 - β - (1 + ε) / M with hDdef
  have hDpos : 0 < D := by linarith
  set X := (ε + β) / D with hXdef
  have hDX : D * X = ε + β := by rw [hXdef]; field_simp
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := by rw [hXdef, div_le_one hDpos]; exact hD
  have hkey : (1 - β) * (1 + X) = 1 + ε + X * ((1 + ε) / M) := by
    rw [hDdef] at hDX; linarith
  refine ⟨iisI ε M, iism ε M, iisx X, rfl, ?_, iis_eq ε β M X hε hβ0 hM hX0 hX1 hkey,
    by simp [iism], by simpa [iisx] using hDX⟩
  refine
    { c_inj := fun a b _ => Subsingleton.elim a b
      edge_ne_inc := by decide
      edge_ne_c := fun _ => by decide
      inc_ne_c := fun _ => by decide
      items_ne := by decide
      val_edge_edge := by simp [iisI, iisV]
      val_c_edge := fun _ => by simp [iisI, iisV]
      val_other_edge := ?_
      val_edge_inc := by simp [iisI, iisV]
      val_inc_inc := by simp [iisI, iisV]
      val_other_inc := ?_
      val_edge_rest := ?_
      val_inc_rest := ?_
      reserve_edge := rfl
      reserve_inc := rfl }
  · intro i h0 hc
    fin_cases i
    · exact absurd rfl h0
    · simp [iisI, iisV]
    · exact absurd rfl (hc ())
  · intro i h0 h1
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [iisI, iisV]
  · intro j h0 h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
  · intro j h1
    fin_cases j
    · simp [iisI, iisV]
    · exact absurd rfl h1
