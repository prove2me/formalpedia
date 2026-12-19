-- Prove2me | solution 1 for AutobidInapprox.corollary_4_4_union_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:25:56.670189+00:00
-- url     : https://prove2.me/submissions/e6bd2259-a4d9-4e02-b331-84fdb4311e23

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_15.hex_ba.Thm_AutobidInapprox_label_gadgets_glue_seq

noncomputable section
open Classical
open AutobidInapprox

namespace LGS

set_option linter.unusedSectionVars false

variable (L : Type) [Fintype L] (η M K : ℝ)

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

def xx : L → Option L → ℝ := fun σ j =>
  match j with
  | none => 1 / (Fintype.card L : ℝ)
  | some σ' => if σ = σ' then 1 else 0

theorem val_none (σ : L) : (labelGadget L η M K).val σ none = η * K := by
  simp [labelGadget]

theorem val_self (σ : L) : (labelGadget L η M K).val σ (some σ) = η * M := by
  simp [labelGadget]

theorem val_ne {σ σ' : L} (h : σ ≠ σ') : (labelGadget L η M K).val σ (some σ') = η := by
  simp [labelGadget, h]

theorem bid_eq (t : ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).bid (fun _ => t) σ j = t * (labelGadget L η M K).val σ j := rfl

theorem price_eq (t : ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).price (fun _ => t) σ j =
      (labelGadget L η M K).highestOther (fun _ => t) σ j := by
  unfold Instance.price Instance.effReserve
  have : (labelGadget L η M K).reserve j = 0 := rfl
  have h2 : (labelGadget L η M K).signal σ j = 0 := rfl
  rw [this, h2, max_self]
  exact max_eq_right (ho_nonneg _ _ _ _)

theorem exists_other (hL : 2 ≤ Fintype.card L) (σ : L) : ∃ σ', σ' ≠ σ :=
  Fintype.exists_ne_of_one_lt_card (by omega) σ

theorem ho_none (hL : 2 ≤ Fintype.card L) (t : ℝ) (htK : 0 ≤ t * (η * K)) (σ : L) :
    (labelGadget L η M K).highestOther (fun _ => t) σ none = t * (η * K) := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ
  apply le_antisymm
  · apply ho_le _ _ σ none htK
    intro i' _
    rw [bid_eq, val_none]
  · have := bid_le_ho (labelGadget L η M K) (fun _ => t) hne none
    rwa [bid_eq, val_none] at this

theorem ho_own (hL : 2 ≤ Fintype.card L) (t : ℝ) (ht : 0 ≤ t * η) (σ : L) :
    (labelGadget L η M K).highestOther (fun _ => t) σ (some σ) = t * η := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ
  apply le_antisymm
  · apply ho_le _ _ σ (some σ) ht
    intro i' hi'
    rw [bid_eq, val_ne L η M K hi']
  · have := bid_le_ho (labelGadget L η M K) (fun _ => t) hne (some σ)
    rwa [bid_eq, val_ne L η M K hne] at this

theorem sum_opt (f : Option L → ℝ) : ∑ j, f j = f none + ∑ σ', f (some σ') :=
  Fintype.sum_option f

theorem row_val (σ : L) :
    ∑ j, xx L σ j * (labelGadget L η M K).val σ j =
      1 / (Fintype.card L : ℝ) * (η * K) + η * M := by
  rw [sum_opt]
  simp only [xx, val_none]
  congr 1
  rw [Finset.sum_eq_single σ]
  · simp [val_self]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem row_pay (hL : 2 ≤ Fintype.card L) (t : ℝ) (ht : 0 ≤ t) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (σ : L) :
    ∑ j, xx L σ j * (labelGadget L η M K).price (fun _ => t) σ j =
      1 / (Fintype.card L : ℝ) * (t * (η * K)) + t * η := by
  rw [sum_opt]
  simp only [xx, price_eq]
  rw [ho_none L η M K hL t (by positivity)]
  congr 1
  rw [Finset.sum_eq_single σ]
  · simp [ho_own L η M K hL t (by positivity)]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem avg_const (T : ℕ) (hT : 1 ≤ T) (c : ℝ) :
    (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [this]
  have hT' : (T : ℝ) ≠ 0 := by positivity
  field_simp

end LGS

theorem second_const (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L) (c : ℝ) :
    c ≤ secondHighest (fun _ : L => c) := by
  obtain ⟨σ⟩ : Nonempty L := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by omega) σ
  unfold secondHighest
  refine (Finset.le_fold_max _).2 (Or.inr ⟨(σ, τ), ?_, by simp⟩)
  simp [Finset.mem_offDiag, Ne.symm hτ]


theorem second_one (L : Type) [Fintype L] : secondHighest (fun _ : L => (1 : ℝ)) ≤ 1 := by
  unfold secondHighest
  exact (Finset.fold_max_le _).2 ⟨zero_le_one, fun p _ => by simp⟩


open LGS in
/-- One gadget, high (multiplier `h`) exactly on the rounds satisfying `P`, of which there are `F`. -/
theorem sched_seq (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K h β : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (h1 : 1 ≤ h) (hM : h ≤ M)
    (T F : ℕ) (hT : 1 ≤ T) (P : ℕ → Prop) [DecidablePred P]
    (hPc : ((Finset.Icc 1 T).filter P).card = F)
    (hros : (F : ℝ) * (η * ((h - 1) * (1 + K / Fintype.card L) - (M - 1))) ≤
      ((T : ℝ) - F) * (η * (M - 1)) + β * T) :
    (labelGadget L η M K).IsSecondPriceSeq T β (fun t _ => if P t then h else 1)
      (fun _ => xx L) := by
  set n : ℝ := (Fintype.card L : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hL
  have hn0 : n ≠ 0 := by linarith
  have hM1 : 1 ≤ M := le_trans h1 hM
  set m : ℕ → L → ℝ := fun t _ => if P t then h else 1 with hmdef
  have hmt : ∀ t, m t = fun _ => (if P t then h else 1) := fun t => rfl
  have hval : ∀ σ, ∑ j, xx L σ j * (labelGadget L η M K).val σ j = 1 / n * (η * K) + η * M :=
    fun σ => by rw [hn]; exact row_val L η M K σ
  have hpayc : ∀ (c : ℝ), 0 ≤ c → ∀ σ,
      ∑ j, xx L σ j * (labelGadget L η M K).highestOther (fun _ => c) σ j =
        1 / n * (c * (η * K)) + c * η := fun c hc σ => by
    have := row_pay L η M K hL c hc hη.le hK σ
    simp only [price_eq] at this
    rw [hn]; exact this
  have hpay : ∀ t σ, ∑ j, xx L σ j * (labelGadget L η M K).highestOther (m t) σ j =
      if P t then 1 / n * (h * (η * K)) + h * η else 1 / n * (1 * (η * K)) + 1 * η := by
    intro t σ
    rw [hmt t]
    split_ifs with ht
    · exact hpayc h (by linarith) σ
    · exact hpayc 1 zero_le_one σ
  have hcol_none : ∑ i : L, xx L i none = 1 := by
    simp only [xx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp
  have hcol_some : ∀ σ', ∑ i : L, xx L i (some σ') = 1 := fun σ' => by
    simp [xx]
  have hTot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T) P
  rw [Nat.card_Icc, hPc] at hTot
  have hFT : F ≤ T := by omega
  have hcardF : (((Finset.Icc 1 T).filter P).card : ℝ) = F := by rw [hPc]
  have hcardR : (((Finset.Icc 1 T).filter (fun t => ¬ P t)).card : ℝ) = (T : ℝ) - F := by
    rw [show ((Finset.Icc 1 T).filter (fun t => ¬ P t)).card = T - F by omega, Nat.cast_sub hFT]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨hT, fun t _ => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  all_goals try dsimp only
  · intro i
    simp only [hmdef]
    split_ifs
    · exact ⟨h1, hM⟩
    · exact ⟨le_rfl, hM1⟩
  · intro i j
    cases j with
    | none =>
      simp only [xx]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ Fintype.card L)
    | some σ' => simp only [xx]; split_ifs <;> norm_num
  · intro i j hx i'
    have hm0 : 0 ≤ m t i := by simp only [hmdef]; split_ifs <;> linarith
    cases j with
    | none => rw [bid_eq, bid_eq, val_none, val_none]
    | some σ' =>
      simp only [xx] at hx
      split_ifs at hx with hσ
      · subst hσ
        rw [bid_eq, bid_eq, val_self]
        by_cases h' : i' = i
        · subst h'; rw [val_self]
        · rw [val_ne L η M K h']
          apply mul_le_mul_of_nonneg_left _ hm0
          nlinarith
      · norm_num at hx
  · intro j
    cases j with
    | none => exact hcol_none
    | some σ' => exact hcol_some σ'
  · change (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, xx L i j * (labelGadget L η M K).val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∑ j, xx L i j * (labelGadget L η M K).highestOther (m t) i j - β
    rw [Finset.sum_congr rfl (fun t _ => hval i), Finset.sum_congr rfl (fun t _ => hpay t i),
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Icc]
    rw [hcardF, hcardR]
    have hTT : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
    rw [hTT]
    rw [ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', ← mul_sub, one_div, inv_mul_le_iff₀ hTpos]
    have hkey : (F : ℝ) * (1 / n * (h * (η * K)) + h * η) +
        ((T : ℝ) - F) * (1 / n * (1 * (η * K)) + 1 * η) - T * (1 / n * (η * K) + η * M) =
        (F : ℝ) * (η * ((h - 1) * (1 + K / n) - (M - 1))) - ((T : ℝ) - F) * (η * (M - 1)) := by
      field_simp; ring
    nlinarith [hkey]

/-- Every round `1 ≤ t ≤ dF` lies in some window `iF < t ≤ iF + F` with `i < d`. -/
theorem window_cover (d F t : ℕ) (ht1 : 1 ≤ t) (htd : t ≤ d * F) :
    ∃ i : Fin d, (i : ℕ) * F < t ∧ t ≤ (i : ℕ) * F + F := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at htd; omega
    · exact h
  have h1 := Nat.div_mul_le_self (t - 1) F
  have h2 := Nat.lt_div_mul_add (a := t - 1) hF
  have hq : (t - 1) / F < d := by
    apply Nat.lt_of_mul_lt_mul_right (a := F)
    omega
  refine ⟨⟨(t - 1) / F, hq⟩, ?_, ?_⟩ <;> simp only <;> omega

theorem window_le (d F : ℕ) (i : Fin d) : (i : ℕ) * F + F ≤ d * F := by
  have := Nat.mul_le_mul_right F (Nat.succ_le_of_lt i.2)
  rwa [Nat.succ_mul] at this

theorem window_card (F T a : ℕ) (ha : a + F ≤ T) :
    ((Finset.Icc 1 T).filter (fun t => a < t ∧ t ≤ a + F)).card = F := by
  have : (Finset.Icc 1 T).filter (fun t => a < t ∧ t ≤ a + F) = Finset.Ioc a (a + F) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this, Nat.card_Ioc]; omega

open LGS in
theorem solution (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L) (d : ℕ)
    (η M K h β : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (h1 : 1 ≤ h) (hM : h ≤ M)
    (T F : ℕ) (hT : 1 ≤ T) (hdF : d * F ≤ T)
    (hros : (F : ℝ) * (η * ((h - 1) * (1 + K / Fintype.card L) - (M - 1))) ≤
      ((T : ℝ) - F) * (η * (M - 1)) + β * T) :
    ∃ (m : ℕ → Fin d × L → ℝ) (x : ℕ → Fin d × L → Fin d × Option L → ℝ),
      (labelGadgets d L η M K).IsSecondPriceSeq T β m x ∧
      (∀ t (i : Fin d) σ, m t (i, σ) = if (i : ℕ) * F < t ∧ t ≤ (i : ℕ) * F + F then h else 1) ∧
      ∀ θ : ℝ, 1 ≤ θ → θ < h →
        ((Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
          secondHighest (fun σ => m t (i, σ)) ≤ θ)).card = T - d * F := by
  have hM1 : 1 ≤ M := le_trans h1 hM
  set mm : Fin d → ℕ → L → ℝ :=
    fun i t _ => if (i : ℕ) * F < t ∧ t ≤ (i : ℕ) * F + F then h else 1 with hmm
  have hseq : ∀ i, (labelGadget L η M K).IsSecondPriceSeq T β (mm i) (fun _ => xx L) := by
    intro i
    exact sched_seq L hL η M K h β hη hK h1 hM T F hT _
      (window_card F T _ ((window_le d F i).trans hdF)) hros
  refine ⟨fun t p => mm p.1 t p.2, fun t p q => if p.1 = q.1 then xx L p.2 q.2 else 0,
    AutobidInapprox.label_gadgets_glue_seq d L η M K β hη.le hK hM1 T hT mm
      (fun _ _ => xx L) hseq, fun t i σ => rfl, ?_⟩
  intro θ hθ1 hθh
  have : (Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
      secondHighest (fun σ => mm i t σ) ≤ θ) = Finset.Icc (d * F + 1) T := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ht1, htT⟩, hle⟩
      refine ⟨?_, htT⟩
      by_contra hlt
      obtain ⟨i, hi1, hi2⟩ := window_cover d F t ht1 (by omega)
      have h2 := hle i
      have := second_const L hL h
      simp only [hmm, if_pos (And.intro hi1 hi2)] at h2
      linarith
    · rintro ⟨htF, htT⟩
      refine ⟨⟨by omega, htT⟩, fun i => ?_⟩
      have hw := window_le d F i
      simp only [hmm, if_neg (show ¬ ((i : ℕ) * F < t ∧ t ≤ (i : ℕ) * F + F) by omega)]
      exact (second_one L).trans hθ1
  rw [this, Nat.card_Icc]; omega
