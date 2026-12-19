-- Prove2me | solution 1 for AutobidInapprox.thm49_small_c_escape
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:29:55.398734+00:00
-- url     : https://prove2.me/submissions/31f73d53-0b11-4032-aab3-92bbe7ed218e

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_4b.hex_80.Thm_AutobidInapprox_msafe_zero_of_matching
import Theorems.hex_b4.hex_ca.Thm_AutobidInapprox_thm49_clause_msafe

noncomputable section
open Classical
open AutobidInapprox

namespace T49E

set_option linter.unusedSectionVars false

theorem ho_eq {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i i0 : N)
    (j : S) (b : ℝ) (hi0 : i0 ≠ i) (hb : I.bid m i0 j = b) (hb0 : 0 ≤ b)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ b) : I.highestOther m i j = b := by
  apply le_antisymm
  · exact (Finset.fold_max_le _).2 ⟨hb0, fun i' hi' => h i' (by simp at hi'; exact hi')⟩
  · rw [← hb]; exact (Finset.le_fold_max _).2 (Or.inr ⟨i0, by simp [hi0], le_rfl⟩)

abbrev NN := (Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 2)
abbrev SS := (Fin 1 × Option (Fin 2)) ⊕ (Fin 2 × Fin 2)

variable (η M K ε : ℝ)

abbrev I0 : Instance NN SS := wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε

def mL : ℝ := (2 * M + K) / (2 + K)

def m0 : NN → ℝ := Sum.elim (fun _ => mL M K) (fun ca => if ca.2 = 0 then M / (1 + ε) else M)

def x0 : NN → SS → ℝ :=
  Sum.elim
    (fun p => Sum.elim (fun q => Option.elim q.2 (1 / 2) (fun τ => if τ = p.2 then 1 else 0))
      (fun _ => 0))
    (fun ca => Sum.elim (fun _ => 0) (fun ck => if ck = ca then 1 else 0))

variable {η M K ε}

theorem mL_ge (hK : 0 < K) (hM : 1 < M) : 1 ≤ mL M K := by
  unfold mL; rw [le_div_iff₀ (by linarith)]; linarith

theorem mL_lt (hK : 0 < K) (hM : 1 < M) : mL M K < M := by
  unfold mL; rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem ho_own (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (σ : Fin 2) :
    (I0 η M K ε).highestOther (m0 M K ε) (Sum.inl (0, σ)) (Sum.inl (0, some σ)) =
      mL M K * η := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  apply ho_eq _ _ _ (Sum.inl (0, σ + 1))
  · fin_cases σ <;> decide
  · fin_cases σ <;> simp [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
  · positivity
  · rintro (⟨a, τ⟩ | ⟨c, k⟩) hne
    · fin_cases a; fin_cases σ <;> fin_cases τ <;>
        simp_all [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
    · simp [Instance.bid, wcspInstance]; positivity

theorem ho_shared (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (σ : Fin 2) :
    (I0 η M K ε).highestOther (m0 M K ε) (Sum.inl (0, σ)) (Sum.inl (0, none)) =
      mL M K * (η * K) := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  apply ho_eq _ _ _ (Sum.inl (0, σ + 1))
  · fin_cases σ <;> decide
  · fin_cases σ <;> simp [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
  · positivity
  · rintro (⟨a, τ⟩ | ⟨c, k⟩) hne
    · fin_cases a; fin_cases σ <;> fin_cases τ <;>
        simp_all [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
    · simp [Instance.bid, wcspInstance]; positivity

theorem ho_clause (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (c : Fin 2) :
    (I0 η M K ε).highestOther (m0 M K ε) (Sum.inr (c, 0)) (Sum.inr (c, 0)) =
      mL M K * (1 / M) := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  have hM0 : 0 < M := by linarith
  apply ho_eq _ _ _ (Sum.inl (0, c))
  · simp
  · simp [Instance.bid, wcspInstance, m0]
  · positivity
  · rintro (⟨a, τ⟩ | ⟨c', k⟩) hne
    · fin_cases a; fin_cases c <;> fin_cases τ <;>
        simp_all [Instance.bid, wcspInstance, m0] <;> positivity
    · fin_cases c <;> fin_cases c' <;> fin_cases k <;>
        simp_all [Instance.bid, wcspInstance, m0] <;> positivity

theorem ho_inc (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (c : Fin 2) :
    (I0 η M K ε).highestOther (m0 M K ε) (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
  have hM0 : 0 < M := by linarith
  apply ho_eq _ _ _ (Sum.inr (c, 0))
  · simp
  · simp [Instance.bid, wcspInstance, m0]; field_simp
  · norm_num
  · rintro (⟨a, τ⟩ | ⟨c', k⟩) hne
    · simp [Instance.bid, wcspInstance]
    · fin_cases c <;> fin_cases c' <;> fin_cases k <;>
        simp_all [Instance.bid, wcspInstance, m0] <;> field_simp <;> linarith

theorem rowV_label (σ : Fin 2) :
    ∑ j, x0 (Sum.inl (0, σ)) j * (I0 η M K ε).val (Sum.inl (0, σ)) j = η * M + η * K / 2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  fin_cases σ <;> simp [x0, wcspInstance, labelGadgets, labelGadget] <;> ring

theorem rowP_label (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (σ : Fin 2) :
    ∑ j, x0 (Sum.inl (0, σ)) j * (I0 η M K ε).highestOther (m0 M K ε) (Sum.inl (0, σ)) j =
      η * M + η * K / 2 := by
  have e1 := ho_own hη hK hε hεM σ
  have e2 := ho_shared hη hK hε hεM σ
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  have hmL : mL M K * (2 + K) = 2 * M + K := by
    unfold mL; field_simp
  fin_cases σ <;> simp_all [x0] <;> linear_combination (η / 2) * hmL

theorem rowV_clause (c : Fin 2) :
    ∑ j, x0 (Sum.inr (c, 0)) j * (I0 η M K ε).val (Sum.inr (c, 0)) j = 1 + ε := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  fin_cases c <;> simp [x0, wcspInstance]

theorem rowP_clause (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (c : Fin 2) :
    ∑ j, x0 (Sum.inr (c, 0)) j * (I0 η M K ε).highestOther (m0 M K ε) (Sum.inr (c, 0)) j =
      mL M K * (1 / M) := by
  have e1 := ho_clause hη hK hε hεM c
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  fin_cases c <;> simp_all [x0]

theorem rowV_inc (c : Fin 2) :
    ∑ j, x0 (Sum.inr (c, 1)) j * (I0 η M K ε).val (Sum.inr (c, 1)) j = 1 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  fin_cases c <;> simp [x0, wcspInstance]

theorem rowP_inc (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (c : Fin 2) :
    ∑ j, x0 (Sum.inr (c, 1)) j * (I0 η M K ε).highestOther (m0 M K ε) (Sum.inr (c, 1)) j = 1 := by
  have e1 := ho_inc hη hK hε hεM c
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.sum_option]
  fin_cases c <;> simp_all [x0]

theorem welfare_round :
    ∑ i, ∑ j, x0 i j * (I0 η M K ε).val i j = η * (2 * M + K) + 2 * (2 + ε) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [rowV_label, rowV_label, rowV_clause, rowV_clause, rowV_inc, rowV_inc]
  ring

theorem m0_bounds (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (i : NN) :
    1 ≤ m0 M K ε i ∧ m0 M K ε i ≤ M := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  have h2 := mL_lt hK (by linarith : (1:ℝ) < M)
  rcases i with p | ⟨c, k⟩
  · exact ⟨h1, h2.le⟩
  · simp only [m0, Sum.elim_inr]
    split_ifs
    · constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    · constructor <;> linarith

theorem x0_range (i : NN) (j : SS) : 0 ≤ x0 i j ∧ x0 i j ≤ 1 := by
  rcases i with ⟨a, σ⟩ | ⟨c, k⟩ <;> rcases j with ⟨a', (_ | τ)⟩ | ⟨c', k'⟩ <;>
    simp [x0] <;> (try split_ifs) <;> norm_num

theorem col_sum (j : SS) : ∑ i, x0 i j = 1 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  rcases j with ⟨a, (_ | τ)⟩ | ⟨c, k⟩
  · simp [x0]; norm_num
  · fin_cases τ <;> simp [x0]
  · fin_cases c <;> fin_cases k <;> simp [x0]

theorem ho_le_bid (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (i : NN) (j : SS)
    (hx : 0 < x0 i j) :
    (I0 η M K ε).highestOther (m0 M K ε) i j ≤ (I0 η M K ε).bid (m0 M K ε) i j := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  have hM0 : 0 < M := by linarith
  rcases i with ⟨a, σ⟩ | ⟨c, k⟩ <;> rcases j with ⟨a', (_ | τ)⟩ | ⟨c', k'⟩
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : a' = 0 := Subsingleton.elim _ _
    rw [ho_shared hη hK hε hεM σ]
    simp [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : a' = 0 := Subsingleton.elim _ _
    simp only [x0, Sum.elim_inl, Option.elim] at hx
    split_ifs at hx with h
    · subst h
      rw [ho_own hη hK hε hεM τ]
      simp [Instance.bid, wcspInstance, labelGadgets, labelGadget, m0]
      apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    · exact absurd hx (lt_irrefl 0)
  · simp [x0] at hx
  · simp [x0] at hx
  · simp [x0] at hx
  · simp only [x0, Sum.elim_inr] at hx
    split_ifs at hx with h
    · obtain ⟨h1', h2'⟩ := Prod.mk.inj h
      subst h1' h2'
      obtain rfl | rfl : k' = 0 ∨ k' = 1 := by fin_cases k' <;> simp
      · rw [ho_clause hη hK hε hεM c']
        have h2 := mL_lt hK (by linarith : (1:ℝ) < M)
        simp [Instance.bid, wcspInstance, m0]
        rw [div_mul_cancel₀ _ (by linarith)]
        calc mL M K * M⁻¹ ≤ M * M⁻¹ := by gcongr
          _ = 1 := by field_simp
          _ ≤ M := by linarith
      · rw [ho_inc hη hK hε hεM c']
        simp [Instance.bid, wcspInstance, m0]; linarith
    · exact absurd hx (lt_irrefl 0)

theorem top_bid (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (i : NN) (j : SS)
    (hx : 0 < x0 i j) : (I0 η M K ε).IsTopBid (m0 M K ε) i j := by
  intro i'
  by_cases h : i' = i
  · rw [h]
  · have h1 : (I0 η M K ε).bid (m0 M K ε) i' j ≤ (I0 η M K ε).highestOther (m0 M K ε) i j :=
      (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)
    exact h1.trans (ho_le_bid hη hK hε hεM i j hx)

theorem row_ros (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (i : NN) :
    ∑ j, x0 i j * (I0 η M K ε).highestOther (m0 M K ε) i j ≤
      ∑ j, x0 i j * (I0 η M K ε).val i j := by
  rcases i with ⟨a, σ⟩ | ⟨c, k⟩
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [rowP_label hη hK hε hεM, rowV_label]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · show ∑ j, x0 (Sum.inr (c, 0)) j * _ ≤ ∑ j, x0 (Sum.inr (c, 0)) j * _
      rw [rowP_clause hη hK hε hεM, rowV_clause]
      have h2 := mL_lt hK (by linarith : (1:ℝ) < M)
      have hM0 : 0 < M := by linarith
      calc mL M K * (1 / M) ≤ M * (1 / M) := by gcongr
        _ = 1 := by field_simp
        _ ≤ 1 + ε := by linarith
    · show ∑ j, x0 (Sum.inr (c, 1)) j * _ ≤ ∑ j, x0 (Sum.inr (c, 1)) j * _
      rw [rowP_inc hη hK hε hεM, rowV_inc]

theorem msafe_le_M {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (μ : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ I.M) (i : N) : I.msafe μ i ≤ I.M := by
  unfold Instance.msafe
  have hs : sSup {mi | 1 ≤ mi ∧ I.PacingDominated i mi} ≤ I.M :=
    Real.sSup_le (fun x hx => by obtain ⟨m', h1, h2, _⟩ := hx.2; linarith) hM
  have hs0 : 0 ≤ sSup {mi | 1 ≤ mi ∧ I.PacingDominated i mi} :=
    Real.sSup_nonneg (fun x hx => by linarith [hx.1])
  nlinarith [mul_nonneg hμ0 hs0]

theorem msafe_label (hη : 0 < η) (hε : 0 < ε) (hεM : 1 + ε < M) (μ : ℝ) (σ : Fin 2) :
    (I0 η M K ε).msafe μ (Sum.inl (0, σ)) = 0 := by
  have hM0 : 0 < M := by linarith
  refine ((msafe_zero_of_matching.1 (I0 η M K ε) (Sum.inl (0, σ)) (Sum.inl (0, σ + 1))
    (Sum.inl (0, some σ)) ?_ ?_ ?_ ?_ ?_).2 μ)
  · fin_cases σ <;> decide
  · show 1 ≤ M; linarith
  · simp [wcspInstance, labelGadgets, labelGadget]; positivity
  · fin_cases σ <;> simp [wcspInstance, labelGadgets, labelGadget] <;> ring
  · rintro (⟨a, τ⟩ | ⟨c, k⟩) h1 h2
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      fin_cases σ <;> fin_cases τ <;> simp_all
    · simp [wcspInstance, labelGadgets, labelGadget]; positivity

theorem avg_const (t₁ t₂ : ℕ) (h : t₁ < t₂) (a : ℝ) :
    (1 / ((t₂ : ℝ) - t₁)) * ∑ _τ ∈ Finset.Icc (t₁ + 1) t₂, a = a := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((t₂ + 1 - (t₁ + 1) : ℕ) : ℝ) = (t₂ : ℝ) - t₁ := by
    rw [show t₂ + 1 - (t₁ + 1) = t₂ - t₁ by omega, Nat.cast_sub h.le]
  rw [this]
  have : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
    have : (t₁ : ℝ) < t₂ := by exact_mod_cast h
    linarith
  field_simp

theorem sum_const_Icc (τ : ℕ) (a : ℝ) : ∑ _t ∈ Finset.Icc 1 τ, a = τ * a := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

theorem ratio_clause (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hεM : 1 + ε < M) (c : Fin 2)
    (τ : ℕ) (hτ : 1 ≤ τ) :
    (I0 η M K ε).ratio (fun _ => m0 M K ε) (fun _ => x0) (Sum.inr (c, 0)) τ =
      ENNReal.ofReal ((1 + ε) * M / mL M K) := by
  have h1 := mL_ge hK (by linarith : (1:ℝ) < M)
  have hM0 : 0 < M := by linarith
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  unfold Instance.ratio Instance.cumValue Instance.cumPayment
  simp only [rowV_clause, rowP_clause hη hK hε hεM, sum_const_Icc]
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

end T49E

open T49E in
theorem solution (η M K ε μ α β : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ)
      (x : ℕ → (Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 2) → (Fin 1 × Option (Fin 2)) ⊕ (Fin 2 × Fin 2) → ℝ),
      (wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε).IsResponsive T α β μ m x ∧
      (∀ t σ, m t (Sum.inl (0, σ)) = (2 * M + K) / (2 + K)) ∧
      (∀ t c, x t (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1) ∧
      (wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε).seqWelfare T x =
        η * (2 * M + K) + 2 * (2 + ε) := by
  have hM1 : (1:ℝ) < M := by linarith
  have hM0 : 0 < M := by linarith
  have hmL1 := mL_ge hK hM1
  have hmLM := mL_lt hK hM1
  set R : ℝ := (1 + ε) * M / mL M K with hRdef
  have hR1 : 1 < R := by
    rw [hRdef, lt_div_iff₀ (by linarith)]; nlinarith
  set cc : ℝ := μ / ((1 - μ) * (R - 1)) with hccdef
  have hcc : 0 < cc := by
    rw [hccdef]; apply div_pos hμ0; apply mul_pos <;> linarith
  have hcc' : cc * (R - 1) * (1 - μ) = μ := by
    have : (1 - μ) * (R - 1) ≠ 0 := by apply ne_of_gt; apply mul_pos <;> linarith
    rw [hccdef, show μ / ((1 - μ) * (R - 1)) * (R - 1) * (1 - μ) =
      μ / ((1 - μ) * (R - 1)) * ((1 - μ) * (R - 1)) by ring, div_mul_cancel₀ _ this]
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun _ => m0 M K ε, fun _ => x0, ⟨⟨hT, fun t _ => ⟨m0_bounds hK hε hεM,
    x0_range, top_bid hη hK hε hεM, col_sum⟩, ?_⟩, ?_, ?_⟩, fun t σ => rfl, ?_, ?_⟩
  · -- RoS
    intro i
    have h := row_ros hη hK hε hεM i
    have : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∑ j, x0 i j * (I0 η M K ε).highestOther (m0 M K ε) i j ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x0 i j * (I0 η M K ε).val i j := by
      gcongr with t _
    show _ ≥ _
    linarith
  · -- Item 2
    intro i t _
    rcases i with ⟨a, σ⟩ | ⟨c, k⟩
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      rw [msafe_label hη hε hεM μ σ]; show (0:ℝ) ≤ mL M K; linarith
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · rw [(thm49_clause_msafe 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε μ hη hK hε hεM c).1]
        show (1 - μ) * (M / (1 + ε)) ≤ M / (1 + ε)
        have : 0 < M / (1 + ε) := by positivity
        nlinarith
      · exact (msafe_le_M (I0 η M K ε) μ hμ0.le hμ1.le hM0.le _).trans
          (by show M ≤ m0 M K ε (Sum.inr (c, 1)); simp [m0])
  · -- Item 3
    refine ⟨cc, hcc, fun s hs i t₁ ht₁ t₂ ht₂ hαt hr => ?_⟩
    have hlt : t₁ < t₂ := by
      have : (0 : ℝ) ≤ α * T := by positivity
      have : (t₁ : ℝ) < t₂ := by linarith
      exact_mod_cast this
    rw [avg_const t₁ t₂ hlt]
    have hIM : (wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε).M = M := rfl
    rw [hIM]
    rcases i with ⟨a, σ⟩ | ⟨c, k⟩
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      rw [msafe_label hη hε hεM μ σ, mul_zero, min_eq_right hM0.le]
      linarith [(m0_bounds hK hε hεM (Sum.inl (0, σ))).1]
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · have ht1 : 1 ≤ t₁ := (Finset.mem_Icc.1 ht₁).1
        have hr1 := hr t₁ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
        rw [ratio_clause hη hK hε hεM c t₁ ht1, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hr1
        rw [(thm49_clause_msafe 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε μ hη hK hε hεM c).1]
        apply min_le_of_right_le
        show (1 + cc * s) * ((1 - μ) * (M / (1 + ε))) ≤ M / (1 + ε)
        have hq : 0 < M / (1 + ε) := by positivity
        have hcs : cc * s ≤ cc * (R - 1) := mul_le_mul_of_nonneg_left (by linarith) hcc.le
        have h2 : (1 + cc * s) * (1 - μ) ≤ 1 := by nlinarith
        calc (1 + cc * s) * ((1 - μ) * (M / (1 + ε)))
            = ((1 + cc * s) * (1 - μ)) * (M / (1 + ε)) := by ring
          _ ≤ 1 * (M / (1 + ε)) := by gcongr
          _ = M / (1 + ε) := one_mul _
      · apply min_le_left
  · intro t c; simp [x0]
  · unfold Instance.seqWelfare
    simp only [welfare_round, sum_const_Icc]
    field_simp
