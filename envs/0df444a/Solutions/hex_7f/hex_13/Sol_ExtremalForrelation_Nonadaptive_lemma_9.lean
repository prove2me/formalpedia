-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:42.220411+00:00
-- url     : https://prove2.me/submissions/2eb0f8a6-016f-4548-b6b4-52138fcafd4e

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_86.hex_6b.Thm_ExtremalForrelation_Nonadaptive_lemma_7
import Theorems.hex_4b.hex_d1.Thm_ExtremalForrelation_Nonadaptive_lemma_8

open Classical

namespace ExtremalForrelation.Nonadaptive.Lemma9Aux
open ExtremalForrelation.Nonadaptive

/-- `χ(z) = (−1)^z`. -/
noncomputable def chi2 (z : ZMod 2) : ℝ := (-1 : ℝ) ^ z.val

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma chi2_zero : chi2 0 = 1 := by simp [chi2]

lemma chi2_one : chi2 1 = -1 := by simp [chi2, ZMod.val_one]

lemma chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [chi2_zero]
  · simp [chi2_zero]
  · simp [chi2_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl, chi2_zero, chi2_one]; norm_num

lemma chi2_sq (a : ZMod 2) : chi2 a * chi2 a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [chi2_zero]
  · simp [chi2_one]

lemma chi2_le_one (a : ZMod 2) : chi2 a ≤ 1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [chi2_zero]
  · rw [chi2_one]; norm_num

lemma chi2_abs (a : ZMod 2) : |chi2 a| = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [chi2_zero]
  · simp [chi2_one]

lemma chi2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, chi2 (f i) = chi2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi2_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, chi2_add]

lemma ite_two_eq (x c : ZMod 2) : (if x = c then (2 : ℝ) else 0) = 1 + chi2 c * chi2 x := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp [chi2_zero, chi2_one] <;> norm_num

variable {α β : Type*} (sF : Finset α) (sG : Finset β)

/-- extension by zero of the first component. -/
noncomputable def e1 (b : (sF → ZMod 2) × (sG → ZMod 2)) (C : α) : ZMod 2 :=
  if h : C ∈ sF then b.1 ⟨C, h⟩ else 0

noncomputable def e2 (b : (sF → ZMod 2) × (sG → ZMod 2)) (D : β) : ZMod 2 :=
  if h : D ∈ sG then b.2 ⟨D, h⟩ else 0

noncomputable def lin (I : Finset α) (J : Finset β) (b : (sF → ZMod 2) × (sG → ZMod 2)) : ZMod 2 :=
  ∑ C ∈ I, e1 sF sG b C + ∑ D ∈ J, e2 sF sG b D

lemma e1_add (b b' : (sF → ZMod 2) × (sG → ZMod 2)) (C : α) :
    e1 sF sG (b + b') C = e1 sF sG b C + e1 sF sG b' C := by
  unfold e1; split_ifs <;> simp

lemma e2_add (b b' : (sF → ZMod 2) × (sG → ZMod 2)) (D : β) :
    e2 sF sG (b + b') D = e2 sF sG b D + e2 sF sG b' D := by
  unfold e2; split_ifs <;> simp

lemma lin_add (I : Finset α) (J : Finset β) (b b' : (sF → ZMod 2) × (sG → ZMod 2)) :
    lin sF sG I J (b + b') = lin sF sG I J b + lin sF sG I J b' := by
  unfold lin; simp only [e1_add, e2_add, Finset.sum_add_distrib]; ring

lemma lin_empty (b : (sF → ZMod 2) × (sG → ZMod 2)) : lin sF sG ∅ ∅ b = 0 := by
  simp [lin]

lemma sum_eq_zero_of_shift (f : (sF → ZMod 2) × (sG → ZMod 2) → ZMod 2)
    (hf : ∀ b b', f (b + b') = f b + f b') (e : (sF → ZMod 2) × (sG → ZMod 2)) (he : f e = 1) :
    ∑ b, chi2 (f b) = 0 := by
  have h1 : ∑ b, chi2 (f b) = ∑ b, chi2 (f (b + e)) :=
    (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun b => rfl)).symm
  have h2 : ∑ b, chi2 (f (b + e)) = - ∑ b, chi2 (f b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hf, he, chi2_add, chi2_one]; ring
  linarith

lemma e1_single (C : α) (hC : C ∈ sF) (C' : α) :
    e1 sF sG ((Pi.single (⟨C, hC⟩ : sF) (1 : ZMod 2)), (0 : sG → ZMod 2)) C' =
      if C' = C then 1 else 0 := by
  unfold e1
  by_cases h : C' ∈ sF
  · rw [dif_pos h]
    by_cases h' : C' = C
    · subst h'; simp
    · rw [if_neg h']
      simp only
      rw [Pi.single_apply, if_neg]
      intro hh; exact h' (congrArg Subtype.val hh)
  · rw [dif_neg h, if_neg]; rintro rfl; exact h hC

lemma e2_single1 (C : α) (hC : C ∈ sF) (D : β) :
    e2 sF sG ((Pi.single (⟨C, hC⟩ : sF) (1 : ZMod 2)), (0 : sG → ZMod 2)) D = 0 := by
  unfold e2; split_ifs <;> rfl

lemma e1_single2 (D : β) (hD : D ∈ sG) (C : α) :
    e1 sF sG ((0 : sF → ZMod 2), (Pi.single (⟨D, hD⟩ : sG) (1 : ZMod 2))) C = 0 := by
  unfold e1; split_ifs <;> rfl

lemma e2_single (D : β) (hD : D ∈ sG) (D' : β) :
    e2 sF sG ((0 : sF → ZMod 2), (Pi.single (⟨D, hD⟩ : sG) (1 : ZMod 2))) D' =
      if D' = D then 1 else 0 := by
  unfold e2
  by_cases h : D' ∈ sG
  · rw [dif_pos h]
    by_cases h' : D' = D
    · subst h'; simp
    · rw [if_neg h']
      simp only
      rw [Pi.single_apply, if_neg]
      intro hh; exact h' (congrArg Subtype.val hh)
  · rw [dif_neg h, if_neg]; rintro rfl; exact h hD

lemma zmod2_ne_one {a b : Prop} [Decidable a] [Decidable b] (h : ¬ (a ↔ b)) :
    ((if a then (1 : ZMod 2) else 0) + if b then 1 else 0) = 1 := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- Character orthogonality. -/
lemma char_orth (I I' : Finset α) (J J' : Finset β) (hI : I ⊆ sF) (hI' : I' ⊆ sF)
    (hJ : J ⊆ sG) (hJ' : J' ⊆ sG) :
    ∑ b : (sF → ZMod 2) × (sG → ZMod 2), chi2 (lin sF sG I J b) * chi2 (lin sF sG I' J' b) =
      if I = I' ∧ J = J' then (Fintype.card ((sF → ZMod 2) × (sG → ZMod 2)) : ℝ) else 0 := by
  simp_rw [← chi2_add]
  have hadd : ∀ b b' : (sF → ZMod 2) × (sG → ZMod 2),
      lin sF sG I J (b + b') + lin sF sG I' J' (b + b') =
        (lin sF sG I J b + lin sF sG I' J' b) + (lin sF sG I J b' + lin sF sG I' J' b') := by
    intro b b'; rw [lin_add, lin_add]; ring
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [← two_mul, show (2 : ZMod 2) = 0 from rfl, chi2_zero]
  · rcases not_and_or.mp h with hne | hne
    · obtain ⟨C, hC⟩ : ∃ C, ¬ (C ∈ I ↔ C ∈ I') := by
        by_contra hc; push Not at hc; exact hne (Finset.ext hc)
      have hCs : C ∈ sF := by
        by_cases h1 : C ∈ I
        · exact hI h1
        · exact hI' (by tauto)
      refine sum_eq_zero_of_shift sF sG _ hadd
        ((Pi.single (⟨C, hCs⟩ : sF) (1 : ZMod 2)), (0 : sG → ZMod 2)) ?_
      simp only [lin, e1_single, e2_single1, Finset.sum_const_zero, add_zero,
        Finset.sum_ite_eq']
      exact zmod2_ne_one hC
    · obtain ⟨D, hD⟩ : ∃ D, ¬ (D ∈ J ↔ D ∈ J') := by
        by_contra hc; push Not at hc; exact hne (Finset.ext hc)
      have hDs : D ∈ sG := by
        by_cases h1 : D ∈ J
        · exact hJ h1
        · exact hJ' (by tauto)
      refine sum_eq_zero_of_shift sF sG _ hadd
        ((0 : sF → ZMod 2), (Pi.single (⟨D, hDs⟩ : sG) (1 : ZMod 2))) ?_
      simp only [lin, e2_single, e1_single2, Finset.sum_const_zero, zero_add,
        Finset.sum_ite_eq']
      exact zmod2_ne_one hD


/-! ## The specific setting -/

variable {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) (s : ZMod 2)

/-- The anchor-answer type. -/
abbrev Ans := (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)

/-- `{C ∈ F : π C ∈ G}`. -/
noncomputable def Fpi (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) : Finset (V n ⧸ K) :=
  (Fset Q K).filter (fun C => π C ∈ Gset Q K)

/-- The right-hand side constant of (10). -/
noncomputable def cc (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (C : V n ⧸ K) : ZMod 2 :=
  dot (anchor Q K C) (anchor Q (orth K) (π C)) + s

noncomputable def eps (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (I : Finset (V n ⧸ K)) : ℝ :=
  ∏ C ∈ I, chi2 (cc Q K s π C)

/-- `X_π(b) = 2^{|E(π)|} 1[b satisfies (10)]`. -/
noncomputable def Xv (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (b : Ans Q K) : ℝ :=
  (2 : ℝ) ^ (Eset Q K π).card * if Sat10 Q K π s b then 1 else 0

lemma card_Eset (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) : (Eset Q K π).card = (Fpi Q K π).card := by
  unfold Eset Fpi
  exact Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)

lemma sat10_iff (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (b : Ans Q K) :
    Sat10 Q K π s b ↔ ∀ C ∈ Fpi Q K π,
      e1 (Fset Q K) (Gset Q K) b C + e2 (Fset Q K) (Gset Q K) b (π C) = cc Q K s π C := by
  constructor
  · intro h C hC
    simp only [Fpi, Finset.mem_filter] at hC
    have := h ⟨C, hC.1⟩ ⟨π C, hC.2⟩ rfl
    simp only [e1, e2, dif_pos hC.1, dif_pos hC.2, cc]
    exact this
  · intro h C D hCD
    have hC : C.1 ∈ Fpi Q K π := by
      simp only [Fpi, Finset.mem_filter]; exact ⟨C.2, hCD ▸ D.2⟩
    have := h C.1 hC
    simp only [e1, e2, dif_pos C.2, hCD, dif_pos D.2, cc] at this
    rw [← hCD]; simpa [hCD] using this

lemma Xv_expand (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (b : Ans Q K) :
    Xv Q K s π b = ∑ I ∈ (Fpi Q K π).powerset,
      eps Q K s π I * chi2 (lin (Fset Q K) (Gset Q K) I (I.image π) b) := by
  have h1 : Xv Q K s π b = ∏ C ∈ Fpi Q K π,
      (if e1 (Fset Q K) (Gset Q K) b C + e2 (Fset Q K) (Gset Q K) b (π C) = cc Q K s π C
        then (2 : ℝ) else 0) := by
    rw [Finset.prod_ite_zero, Finset.prod_const, Xv, card_Eset]
    by_cases h : Sat10 Q K π s b
    · rw [if_pos h, if_pos ((sat10_iff Q K s π b).mp h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h ((sat10_iff Q K s π b).mpr h')), mul_zero]
  rw [h1]
  simp_rw [ite_two_eq]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun I hI => ?_)
  rw [Finset.prod_mul_distrib, eps]
  congr 1
  rw [chi2_sum, lin, Finset.sum_add_distrib, Finset.sum_image (fun x _ y _ h => π.injective h)]


lemma Yv_expand (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (b : Ans Q K) :
    Xv Q K s π b - 1 = ∑ I ∈ (Fpi Q K π).powerset.erase ∅,
      eps Q K s π I * chi2 (lin (Fset Q K) (Gset Q K) I (I.image π) b) := by
  rw [Xv_expand, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp [eps, lin_empty, chi2_zero]

lemma eps_abs (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (I : Finset (V n ⧸ K)) :
    |eps Q K s π I| = 1 := by
  rw [eps, Finset.abs_prod]; simp [chi2_abs]

/-- `#{(I, J) : I ⊆ F, J ⊆ G, |I| = |J| ≥ 1, π(I) = J = π'(I)}`. -/
noncomputable def Mv (π π' : (V n ⧸ K) ≃ (V n ⧸ orth K)) : ℝ :=
  ∑ I ∈ (Fset Q K).powerset, ∑ J ∈ (Gset Q K).powerset,
    if 1 ≤ I.card ∧ I.card = J.card then
      (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0) else 0

lemma mem_P_sub {π : (V n ⧸ K) ≃ (V n ⧸ orth K)} {I : Finset (V n ⧸ K)}
    (hI : I ∈ (Fpi Q K π).powerset.erase ∅) :
    I ⊆ Fset Q K ∧ I.image π ⊆ Gset Q K ∧ I ≠ ∅ := by
  rw [Finset.mem_erase, Finset.mem_powerset] at hI
  refine ⟨fun x hx => (Finset.mem_filter.mp (hI.2 hx)).1, fun y hy => ?_, hI.1⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp (hI.2 hx)).2

lemma count_le_Mv (π π' : (V n ⧸ K) ≃ (V n ⧸ orth K)) :
    ∑ I ∈ (Fpi Q K π).powerset.erase ∅, ∑ I' ∈ (Fpi Q K π').powerset.erase ∅,
      (if I = I' ∧ I.image π = I'.image π' then (1 : ℝ) else 0) ≤ Mv Q K π π' := by
  have hnn : ∀ I : Finset (V n ⧸ K), 0 ≤ ∑ J ∈ (Gset Q K).powerset,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) := by
    intro I
    refine Finset.sum_nonneg (fun J _ => ?_)
    split_ifs <;> norm_num
  calc _ ≤ ∑ I ∈ (Fpi Q K π).powerset.erase ∅, ∑ J ∈ (Gset Q K).powerset,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) := by
        refine Finset.sum_le_sum (fun I hI => ?_)
        obtain ⟨hIF, hIG, hI0⟩ := mem_P_sub Q K hI
        have key : (∑ I' ∈ (Fpi Q K π').powerset.erase ∅,
            if I = I' ∧ I.image π = I'.image π' then (1 : ℝ) else 0) =
            if I ∈ (Fpi Q K π').powerset.erase ∅ then
              (if I.image π = I.image π' then (1 : ℝ) else 0) else 0 := by
          rw [← Finset.sum_ite_eq ((Fpi Q K π').powerset.erase ∅) I
            (fun I' => if I.image π = I'.image π' then (1 : ℝ) else 0)]
          refine Finset.sum_congr rfl (fun I' _ => ?_)
          by_cases h : I = I'
          · subst h; simp
          · simp [h]
        rw [key]
        split_ifs with h h'
        · have hJ : I.image π ∈ (Gset Q K).powerset := Finset.mem_powerset.mpr hIG
          refine le_trans ?_ (Finset.single_le_sum (fun J _ => ?_) hJ)
          · have hc : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
            have hc2 : I.card = (I.image π).card :=
              (Finset.card_image_of_injective _ π.injective).symm
            rw [if_pos ⟨hc, hc2⟩, if_pos rfl, if_pos h'.symm]; norm_num
          · split_ifs <;> norm_num
        · exact hnn I
        · exact hnn I
    _ ≤ Mv Q K π π' := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun I _ _ => hnn I)
        exact Finset.mem_powerset.mpr (mem_P_sub Q K hI).1

lemma corr_le (π π' : (V n ⧸ K) ≃ (V n ⧸ orth K)) :
    ∑ b : Ans Q K, (Xv Q K s π b - 1) * (Xv Q K s π' b - 1) ≤
      (Fintype.card (Ans Q K) : ℝ) * Mv Q K π π' := by
  simp_rw [Yv_expand, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ I ∈ (Fpi Q K π).powerset.erase ∅, ∑ I' ∈ (Fpi Q K π').powerset.erase ∅,
      (Fintype.card (Ans Q K) : ℝ) *
        (if I = I' ∧ I.image π = I'.image π' then (1 : ℝ) else 0)) ?_ ?_
  · refine Finset.sum_le_sum (fun I hI => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun I' hI' => ?_)
    obtain ⟨h1, h2, -⟩ := mem_P_sub Q K hI
    obtain ⟨h1', h2', -⟩ := mem_P_sub Q K hI'
    have : ∑ b : Ans Q K, eps Q K s π I * chi2 (lin (Fset Q K) (Gset Q K) I (I.image π) b) *
        (eps Q K s π' I' * chi2 (lin (Fset Q K) (Gset Q K) I' (I'.image π') b)) =
        eps Q K s π I * eps Q K s π' I' * ∑ b : Ans Q K,
          chi2 (lin (Fset Q K) (Gset Q K) I (I.image π) b) *
            chi2 (lin (Fset Q K) (Gset Q K) I' (I'.image π') b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [this, char_orth _ _ _ _ _ _ h1 h1' h2 h2']
    have he : eps Q K s π I * eps Q K s π' I' ≤ 1 := by
      have := le_abs_self (eps Q K s π I * eps Q K s π' I')
      rw [abs_mul, eps_abs, eps_abs, mul_one] at this; exact this
    split_ifs
    · rw [mul_one]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) he
    · simp
  · simp_rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (count_le_Mv Q K π π') (Nat.cast_nonneg _)

lemma matchProb_eq (H : V n ⧸ K → V n ⧸ orth K → Prop) (I : Finset (V n ⧸ K))
    (J : Finset (V n ⧸ orth K)) :
    matchProb H I J = (((PMs H).filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J)).card : ℝ) /
      (PMs H).card := by
  unfold matchProb
  have hinj : Function.Injective (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => (⇑π : V n ⧸ K → V n ⧸ orth K)) :=
    fun a b h => Equiv.ext (congrFun h)
  simp only [Finset.pure_def, Finset.bind_def, Finset.sup_singleton_apply]
  congr 2
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨π, hπ, rfl⟩, h⟩; exact ⟨π, ⟨hπ, h⟩, rfl⟩
  · rintro ⟨π, ⟨hπ, h⟩, rfl⟩; exact ⟨⟨π, hπ, rfl⟩, h⟩

lemma sum_Mv (H : V n ⧸ K → V n ⧸ orth K → Prop) :
    ∑ π ∈ PMs H, ∑ π' ∈ PMs H, Mv Q K π π' =
      ((PMs H).card : ℝ) ^ 2 * sumSqMatchProb Q K H := by
  by_cases hN : (PMs H).card = 0
  · rw [Finset.card_eq_zero.mp hN]; simp
  have hN' : ((PMs H).card : ℝ) ≠ 0 := by exact_mod_cast hN
  unfold Mv sumSqMatchProb
  calc _ = ∑ π ∈ PMs H, ∑ I ∈ (Fset Q K).powerset, ∑ π' ∈ PMs H, ∑ J ∈ (Gset Q K).powerset,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ π ∈ PMs H, ∑ I ∈ (Fset Q K).powerset, ∑ J ∈ (Gset Q K).powerset, ∑ π' ∈ PMs H,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ I ∈ (Fset Q K).powerset, ∑ π ∈ PMs H, ∑ J ∈ (Gset Q K).powerset, ∑ π' ∈ PMs H,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) := Finset.sum_comm
    _ = ∑ I ∈ (Fset Q K).powerset, ∑ J ∈ (Gset Q K).powerset, ∑ π ∈ PMs H, ∑ π' ∈ PMs H,
      (if 1 ≤ I.card ∧ I.card = J.card then
        (if I.image π = J then (1 : ℝ) else 0) * (if I.image π' = J then (1 : ℝ) else 0)
        else 0) := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      split_ifs with hc
      · rw [← Finset.sum_mul_sum, Finset.sum_boole, matchProb_eq]
        field_simp
      · simp


/-! ## Shifting transcripts by anchor-answer offsets -/

lemma memF_of_mem {x : V n} (hx : x ∈ Q) :
    (Submodule.Quotient.mk x : V n ⧸ K) ∈ Fset Q K := Finset.mem_image_of_mem _ hx

lemma memG_of_mem {x : V n} (hx : x ∈ Q) :
    (Submodule.Quotient.mk x : V n ⧸ orth K) ∈ Gset Q K := Finset.mem_image_of_mem _ hx

/-- `(a • τ)(x) = τ(x) + (a₁(coset_K x), a₂(coset_{K⊥} x))`. -/
noncomputable def shift (a : Ans Q K) (τ : Transcript Q) : Transcript Q :=
  fun x => τ x + (a.1 ⟨Submodule.Quotient.mk x.1, memF_of_mem Q K x.2⟩,
    a.2 ⟨Submodule.Quotient.mk x.1, memG_of_mem Q K x.2⟩)

lemma tval_shift (a : Ans Q K) (τ : Transcript Q) {x : V n} (hx : x ∈ Q) :
    tval (shift Q K a τ) x = tval τ x + (a.1 ⟨Submodule.Quotient.mk x, memF_of_mem Q K hx⟩,
      a.2 ⟨Submodule.Quotient.mk x, memG_of_mem Q K hx⟩) := by
  simp only [tval, dif_pos hx]; rfl

lemma shift_shift (a : Ans Q K) : Function.Involutive (shift Q K a) := by
  intro τ; funext x
  simp only [shift, add_assoc]
  rw [show ∀ p : ZMod 2 × ZMod 2, p + p = 0 from
    fun p => Prod.ext (zmod2_add_self _) (zmod2_add_self _), add_zero]

lemma shift_fst_pair (a : Ans Q K) (τ : Transcript Q) {x x' : V n} (hx : x ∈ Q) (hx' : x' ∈ Q)
    (h : (Submodule.Quotient.mk x : V n ⧸ K) = Submodule.Quotient.mk x') :
    (tval (shift Q K a τ) x).1 + (tval (shift Q K a τ) x').1 = (tval τ x).1 + (tval τ x').1 := by
  rw [tval_shift Q K a τ hx, tval_shift Q K a τ hx']
  simp only [Prod.fst_add]
  have : (⟨Submodule.Quotient.mk x, memF_of_mem Q K hx⟩ : Fset Q K) =
      ⟨Submodule.Quotient.mk x', memF_of_mem Q K hx'⟩ := Subtype.ext h
  rw [this, add_add_add_comm, zmod2_add_self, add_zero]

lemma shift_snd_pair (a : Ans Q K) (τ : Transcript Q) {y y' : V n} (hy : y ∈ Q) (hy' : y' ∈ Q)
    (h : (Submodule.Quotient.mk y : V n ⧸ orth K) = Submodule.Quotient.mk y') :
    (tval (shift Q K a τ) y).2 + (tval (shift Q K a τ) y').2 = (tval τ y).2 + (tval τ y').2 := by
  rw [tval_shift Q K a τ hy, tval_shift Q K a τ hy']
  simp only [Prod.snd_add]
  have : (⟨Submodule.Quotient.mk y, memG_of_mem Q K hy⟩ : Gset Q K) =
      ⟨Submodule.Quotient.mk y', memG_of_mem Q K hy'⟩ := Subtype.ext h
  rw [this, add_add_add_comm, zmod2_add_self, add_zero]

lemma pinGraph_shift (a : Ans Q K) (τ : Transcript Q) :
    pinGraph Q K (shift Q K a τ) = pinGraph Q K τ := by
  funext C D
  apply propext
  unfold pinGraph
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx x' hx' hxC hx'C y hy => ?_, fun y hy y' hy' hyD hy'D x hx => ?_⟩
    · rw [← shift_fst_pair Q K a τ hx hx' (hxC.trans hx'C.symm)]
      exact h1 x hx x' hx' hxC hx'C y hy
    · rw [← shift_snd_pair Q K a τ hy hy' (hyD.trans hy'D.symm)]
      exact h2 y hy y' hy' hyD hy'D x hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx x' hx' hxC hx'C y hy => ?_, fun y hy y' hy' hyD hy'D x hx => ?_⟩
    · rw [shift_fst_pair Q K a τ hx hx' (hxC.trans hx'C.symm)]
      exact h1 x hx x' hx' hxC hx'C y hy
    · rw [shift_snd_pair Q K a τ hy hy' (hyD.trans hy'D.symm)]
      exact h2 y hy y' hy' hyD hy'D x hx

lemma minBin_mem' (t : Finset (V n)) (ht : t.Nonempty) : minBin t ∈ t := by
  unfold minBin; rw [dif_pos ht]; exact (t.exists_min_image binVal ht).choose_spec.1

lemma anchor_spec (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W)
    (hc : c ∈ Q.image (fun x => (Submodule.Quotient.mk x : V n ⧸ W))) :
    anchor Q W c ∈ Q ∧ Submodule.Quotient.mk (anchor Q W c) = c := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have := minBin_mem' (Q.filter (fun y => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp [hx]⟩
  unfold anchor
  simpa using this

lemma anchorAns_shift (a : Ans Q K) (τ : Transcript Q) :
    anchorAns Q K (shift Q K a τ) = anchorAns Q K τ + a := by
  refine Prod.ext (funext fun C => ?_) (funext fun D => ?_)
  · obtain ⟨hmem, hmk⟩ := anchor_spec Q K C.1 C.2
    simp only [anchorAns, Prod.fst_add, Pi.add_apply]
    rw [tval_shift Q K a τ hmem]
    simp only [Prod.fst_add]
    exact congrArg _ (congrArg a.1 (Subtype.ext hmk))
  · obtain ⟨hmem, hmk⟩ := anchor_spec Q (orth K) D.1 D.2
    simp only [anchorAns, Prod.snd_add, Pi.add_apply]
    rw [tval_shift Q K a τ hmem]
    simp only [Prod.snd_add]
    exact congrArg _ (congrArg a.2 (Subtype.ext hmk))

lemma sum_shift (a : Ans Q K) (F : Transcript Q → ℝ) :
    ∑ τ, F (shift Q K a τ) = ∑ τ, F τ :=
  Fintype.sum_bijective (shift Q K a) (shift_shift Q K a).bijective _ _ (fun _ => rfl)


/-! ## The laws `ρ(· | K)` and `μ_s(· | K)` in terms of perfect matchings -/

/-- `w = 2^{−|F|−|G|} / #bijections`. -/
noncomputable def wt : ℝ :=
  (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) /
    (Fintype.card ((V n ⧸ K) ≃ (V n ⧸ orth K)) : ℝ)

lemma wt_nonneg : 0 ≤ wt Q K := by
  unfold wt; positivity

lemma rhoK_eq {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (τ : Transcript Q) :
    rhoK Q K τ = wt Q K * ((PMs (pinGraph Q K τ)).card : ℝ) := by
  unfold rhoK uavg
  rw [Finset.sum_congr rfl (fun π _ => (lemma_7 hn Q K hK π).2.2.2 τ), ← Finset.mul_sum,
    Finset.sum_boole, wt]
  have : (Finset.univ.filter (fun π => Compat Q K π τ)) = PMs (pinGraph Q K τ) := rfl
  rw [this]; ring

lemma muK_eq {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) (τ : Transcript Q) :
    muK Q s K τ = wt Q K * ∑ π ∈ PMs (pinGraph Q K τ), Xv Q K s π (anchorAns Q K τ) := by
  unfold muK uavg
  have h : ∀ π : (V n ⧸ K) ≃ (V n ⧸ orth K), muKP Q s K π τ =
      (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) *
        (if Compat Q K π τ then Xv Q K s π (anchorAns Q K τ) else 0) := by
    intro π
    rw [(lemma_8 hn Q K hK s π).2.2.2.2 τ, Xv,
      show (-((Fset Q K).card : ℤ) - (Gset Q K).card + (Eset Q K π).card) =
        (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) + ((Eset Q K π).card : ℕ) by
          push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_natCast]
    by_cases h1 : Compat Q K π τ <;> by_cases h2 : Sat10 Q K π s (anchorAns Q K τ) <;>
      simp [CompatS, h1, h2]
  rw [Finset.sum_congr rfl (fun π _ => h π), ← Finset.mul_sum, ← Finset.sum_filter, wt]
  have : (Finset.univ.filter (fun π => Compat Q K π τ)) = PMs (pinGraph Q K τ) := rfl
  rw [this]; ring

lemma rhoK_nonneg {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (τ : Transcript Q) : 0 ≤ rhoK Q K τ := by
  rw [rhoK_eq hn Q K hK]; exact mul_nonneg (wt_nonneg Q K) (Nat.cast_nonneg _)

lemma sum_rhoKP (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) : ∑ τ : Transcript Q, rhoKP Q K π τ = 1 := by
  unfold rhoKP uprob uavg
  rw [← Finset.sum_div, Finset.sum_comm]
  refine (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr ?_
  rw [← Finset.card_univ, Finset.cast_card]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (transcript Q (fFun K π y.1) (gFun K π y.2))]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_rhoK_le : ∑ τ : Transcript Q, rhoK Q K τ ≤ 1 := by
  unfold rhoK uavg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_rhoKP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rcases eq_or_ne (Fintype.card ((V n ⧸ K) ≃ (V n ⧸ orth K))) 0 with h | h
  · rw [h]; simp
  · rw [div_self (Nat.cast_ne_zero.mpr h)]


/-! ## The chi-square bound via orbit averaging -/

/-- `(μ − ρ)²/ρ` on the support of `ρ`, `0` elsewhere. -/
noncomputable def Phi (τ : Transcript Q) : ℝ :=
  if 0 < rhoK Q K τ then (muK Q s K τ - rhoK Q K τ) ^ 2 / rhoK Q K τ else 0

lemma Phi_nonneg (τ : Transcript Q) : 0 ≤ Phi Q K s τ := by
  unfold Phi; split_ifs with h
  · exact div_nonneg (sq_nonneg _) h.le
  · exact le_refl _

lemma phi_orbit {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) (τ : Transcript Q) :
    ∑ a : Ans Q K, Phi Q K s (shift Q K a τ) ≤
      (Fintype.card (Ans Q K) : ℝ) * (rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ)) := by
  have hρ : ∀ a, rhoK Q K (shift Q K a τ) = rhoK Q K τ := by
    intro a; rw [rhoK_eq hn Q K hK, rhoK_eq hn Q K hK, pinGraph_shift]
  have hμ : ∀ a, muK Q s K (shift Q K a τ) = wt Q K * ∑ π ∈ PMs (pinGraph Q K τ),
      Xv Q K s π (anchorAns Q K τ + a) := by
    intro a; rw [muK_eq hn Q K hK, pinGraph_shift, anchorAns_shift]
  by_cases hpos : 0 < rhoK Q K τ
  swap
  · have h0 : rhoK Q K τ = 0 := le_antisymm (not_lt.mp hpos) (rhoK_nonneg hn Q K hK τ)
    have : ∀ a, Phi Q K s (shift Q K a τ) = 0 := fun a => by rw [Phi, hρ, if_neg hpos]
    simp only [this, Finset.sum_const_zero, h0, zero_mul, mul_zero, le_refl]
  have hpos' := hpos
  rw [rhoK_eq hn Q K hK] at hpos'
  have hw : 0 < wt Q K := lt_of_le_of_ne (wt_nonneg Q K)
    (fun h => by rw [← h, zero_mul] at hpos'; exact lt_irrefl _ hpos')
  have hN : (0 : ℝ) < (PMs (pinGraph Q K τ)).card := lt_of_le_of_ne (Nat.cast_nonneg _)
    (fun h => by rw [← h, mul_zero] at hpos'; exact lt_irrefl _ hpos')
  have key : ∀ a, Phi Q K s (shift Q K a τ) = wt Q K / (PMs (pinGraph Q K τ)).card *
      (∑ π ∈ PMs (pinGraph Q K τ), (Xv Q K s π (anchorAns Q K τ + a) - 1)) ^ 2 := by
    intro a
    rw [Phi, hρ, if_pos hpos, hμ, rhoK_eq hn Q K hK, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => key a), ← Finset.mul_sum]
  have reidx : ∑ a : Ans Q K,
      (∑ π ∈ PMs (pinGraph Q K τ), (Xv Q K s π (anchorAns Q K τ + a) - 1)) ^ 2 =
      ∑ b : Ans Q K, (∑ π ∈ PMs (pinGraph Q K τ), (Xv Q K s π b - 1)) ^ 2 :=
    Fintype.sum_equiv (Equiv.addLeft (anchorAns Q K τ)) _ _ (fun a => rfl)
  rw [reidx]
  have hsq : ∑ b : Ans Q K, (∑ π ∈ PMs (pinGraph Q K τ), (Xv Q K s π b - 1)) ^ 2 ≤
      (Fintype.card (Ans Q K) : ℝ) *
        (((PMs (pinGraph Q K τ)).card : ℝ) ^ 2 * sumSqMatchProb Q K (pinGraph Q K τ)) := by
    calc _ = ∑ π ∈ PMs (pinGraph Q K τ), ∑ π' ∈ PMs (pinGraph Q K τ),
          ∑ b : Ans Q K, (Xv Q K s π b - 1) * (Xv Q K s π' b - 1) := by
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ π ∈ PMs (pinGraph Q K τ), ∑ π' ∈ PMs (pinGraph Q K τ),
          (Fintype.card (Ans Q K) : ℝ) * Mv Q K π π' :=
          Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun π' _ => corr_le Q K s π π'))
      _ = _ := by
          simp_rw [← Finset.mul_sum]
          rw [sum_Mv]
  calc _ ≤ wt Q K / (PMs (pinGraph Q K τ)).card * ((Fintype.card (Ans Q K) : ℝ) *
        (((PMs (pinGraph Q K τ)).card : ℝ) ^ 2 * sumSqMatchProb Q K (pinGraph Q K τ))) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hw.le hN.le)
    _ = _ := by
        rw [rhoK_eq hn Q K hK]
        field_simp

lemma phi_le {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) :
    ∑ τ : Transcript Q, Phi Q K s τ ≤
      ∑ τ : Transcript Q, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ) := by
  have hA : (0 : ℝ) < Fintype.card (Ans Q K) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hA
  calc (Fintype.card (Ans Q K) : ℝ) * ∑ τ : Transcript Q, Phi Q K s τ
      = ∑ a : Ans Q K, ∑ τ : Transcript Q, Phi Q K s τ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ a : Ans Q K, ∑ τ : Transcript Q, Phi Q K s (shift Q K a τ) :=
        Finset.sum_congr rfl (fun a _ => (sum_shift Q K a _).symm)
    _ = ∑ τ : Transcript Q, ∑ a : Ans Q K, Phi Q K s (shift Q K a τ) := Finset.sum_comm
    _ ≤ ∑ τ : Transcript Q, (Fintype.card (Ans Q K) : ℝ) *
          (rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ)) :=
        Finset.sum_le_sum (fun τ _ => phi_orbit hn Q K hK s τ)
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma term_eq {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) (τ : Transcript Q) :
    rhoK Q K τ * |Lratio Q K s τ - 1| = Real.sqrt (rhoK Q K τ) * Real.sqrt (Phi Q K s τ) := by
  unfold Lratio Phi
  by_cases hpos : 0 < rhoK Q K τ
  · rw [if_pos hpos, ← Real.sqrt_mul hpos.le]
    have h1 : rhoK Q K τ * ((muK Q s K τ - rhoK Q K τ) ^ 2 / rhoK Q K τ) =
        (muK Q s K τ - rhoK Q K τ) ^ 2 := by field_simp
    have h2 : muK Q s K τ - rhoK Q K τ = rhoK Q K τ * (muK Q s K τ / rhoK Q K τ - 1) := by
      field_simp
    rw [h1, Real.sqrt_sq_eq_abs, h2, abs_mul, abs_of_pos hpos]
  · have h0 : rhoK Q K τ = 0 := le_antisymm (not_lt.mp hpos) (rhoK_nonneg hn Q K hK τ)
    rw [if_neg hpos, h0]; simp

end ExtremalForrelation.Nonadaptive.Lemma9Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma9Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) :
    ∑ τ : Transcript Q, rhoK Q K τ * |Lratio Q K s τ - 1| ≤
      Real.sqrt (∑ τ : Transcript Q, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ)) := by
  calc ∑ τ : Transcript Q, rhoK Q K τ * |Lratio Q K s τ - 1|
      = ∑ τ : Transcript Q, Real.sqrt (rhoK Q K τ) * Real.sqrt (Phi Q K s τ) :=
        Finset.sum_congr rfl (fun τ _ => term_eq hn Q K hK s τ)
    _ ≤ Real.sqrt (∑ τ : Transcript Q, rhoK Q K τ) *
          Real.sqrt (∑ τ : Transcript Q, Phi Q K s τ) :=
        Real.sum_sqrt_mul_sqrt_le _ (rhoK_nonneg hn Q K hK) (Phi_nonneg Q K s)
    _ ≤ 1 * Real.sqrt (∑ τ : Transcript Q, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ)) :=
        mul_le_mul ((Real.sqrt_le_sqrt (sum_rhoK_le Q K)).trans_eq Real.sqrt_one)
          (Real.sqrt_le_sqrt (phi_le hn Q K hK s)) (Real.sqrt_nonneg _) zero_le_one
    _ = _ := one_mul _
