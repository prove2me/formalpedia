-- Prove2me | solution 1 for MixedPB.equal_split_arbitrary_preselection_no_min_share_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:57:38.256657+00:00
-- url     : https://prove2.me/submissions/122eae39-f94c-4db4-90c9-f999e49bfd77

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_57.hex_bb.Def_MixedPB_Prop6Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace MSProp6

attribute [local instance] Classical.propDecidable

variable (l k : ℕ)

theorem app_pre (i : Fin (8 * l)) (j : Fin (4 * l)) :
    Prop6Project.pre j ∈ prop6Approvals l k i ↔ i.val = j.val := by
  unfold prop6Approvals; rw [Finset.mem_filter]; simp

theorem app_common (i : Fin (8 * l)) (c : Fin (2 * k)) :
    Prop6Project.common c ∈ prop6Approvals l k i ↔ i.val < 4 * l := by
  unfold prop6Approvals; rw [Finset.mem_filter]; simp

theorem app_big (i : Fin (8 * l)) :
    Prop6Project.big ∈ prop6Approvals l k i ↔ 4 * l ≤ i.val := by
  unfold prop6Approvals; rw [Finset.mem_filter]; simp

theorem pre_mem (p : Prop6Project l k) :
    p ∈ prop6Preselected l k ↔ ∃ j, p = .pre j := by
  unfold prop6Preselected; rw [Finset.mem_filter]; cases p <;> simp

theorem out_mem (p : Prop6Project l k) :
    p ∈ prop6Outcome l k ↔ (p = .big ∨ ∃ j, p = .pre j) := by
  unfold prop6Outcome; rw [Finset.mem_insert, pre_mem]

variable {l k}

def I6 (hl : 0 < l) (hk : 0 < k) : Instance (8 * l) (Prop6Project l k) where
  budget := 8 * l
  approvals := prop6Approvals l k
  cost := prop6Cost l k
  n_pos := by omega
  budget_pos := by have : (0 : ℝ) < l := by exact_mod_cast hl
                   positivity
  cost_pos := fun p => by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    have : (0 : ℝ) < k := by exact_mod_cast hk
    cases p <;> simp only [prop6Cost] <;> positivity
  support_nonempty := fun p => by
    cases p with
    | pre j => exact ⟨⟨j.val, by omega⟩, by rw [Finset.mem_filter, app_pre]; simp⟩
    | common c => exact ⟨⟨0, by omega⟩, by rw [Finset.mem_filter, app_common]; simp; omega⟩
    | big => exact ⟨⟨4 * l, by omega⟩, by rw [Finset.mem_filter, app_big]; simp⟩

variable (hl : 0 < l) (hk : 0 < k)

theorem cost_common (c : Fin (2 * k)) : (I6 hl hk).cost (.common c) = 1 / k := by
  show (8 * l : ℝ) / (8 * k * l : ℝ) = 1 / k
  have : (0 : ℝ) < l := by exact_mod_cast hl
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

theorem cost_pre (j : Fin (4 * l)) : (I6 hl hk).cost (.pre j) = 1 := rfl
theorem cost_big : (I6 hl hk).cost .big = 4 * l := rfl

theorem supp_pre (j : Fin (4 * l)) :
    supporters (I6 hl hk) (.pre j) = {⟨j.val, by omega⟩} := by
  ext i; rw [supporters, Finset.mem_filter]; show _ ∧ _ ∈ prop6Approvals l k i ↔ _
  rw [app_pre]; simp [Fin.ext_iff]

theorem supp_big :
    supporters (I6 hl hk) .big = Finset.univ.filter fun i : Fin (8 * l) => 4 * l ≤ i.val := by
  ext i; rw [supporters, Finset.mem_filter, Finset.mem_filter]; show _ ∧ _ ∈ prop6Approvals l k i ↔ _
  rw [app_big]

theorem supp_common (c : Fin (2 * k)) :
    supporters (I6 hl hk) (.common c) = Finset.univ.filter fun i : Fin (8 * l) => i.val < 4 * l := by
  ext i; rw [supporters, Finset.mem_filter, Finset.mem_filter]; show _ ∧ _ ∈ prop6Approvals l k i ↔ _
  rw [app_common]

/-- Sum of the low-voter indicator. -/
theorem sum_low (f : Fin (8 * l) → ℝ) (hf : ∀ i, f i = if i.val < 4 * l then 1 else 0) :
    ∑ i, f i = 4 * l := by
  rw [Finset.sum_congr rfl fun i _ => hf i]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 4 * l then (1 : ℝ) else 0)]
  have h8 : 8 * l = 4 * l + 4 * l := by omega
  rw [h8, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)]
  rw [Finset.sum_congr rfl fun i _ => if_neg (by omega : ¬ (4 * l + i < 4 * l))]
  simp

theorem card_low :
    ((Finset.univ.filter fun i : Fin (8 * l) => i.val < 4 * l).card : ℝ) = 4 * l := by
  rw [Finset.card_filter]; push_cast
  exact sum_low _ fun i => by split_ifs <;> simp

theorem card_high :
    ((Finset.univ.filter fun i : Fin (8 * l) => 4 * l ≤ i.val).card : ℝ) = 4 * l := by
  rw [Finset.card_filter]; push_cast
  have := sum_low (l := l) (fun i => if i.val < 4 * l then 1 else 0) fun i => rfl
  have h2 : ∑ i : Fin (8 * l), (if 4 * l ≤ i.val then (1 : ℝ) else 0)
      = ∑ i : Fin (8 * l), (1 - if i.val < 4 * l then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> first | omega | simp
  rw [h2, Finset.sum_sub_distrib, this]; simp; push_cast; ring

def π6 : Fin (8 * l) → ℝ := fun i => if i.val < 4 * l then 1 else 0
def b6 : Fin (8 * l) → ℝ := fun i => if i.val < 4 * l then 0 else 1

theorem pre_inter (i : Fin (8 * l)) :
    prop6Preselected l k ∩ (I6 hl hk).approvals i =
      if h : i.val < 4 * l then {Prop6Project.pre ⟨i.val, h⟩} else ∅ := by
  ext p; rw [Finset.mem_inter, pre_mem]; show _ ∧ p ∈ prop6Approvals l k i ↔ _
  split_ifs with h
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩; rw [app_pre] at hj; congr 1; ext; exact hj.symm
    · rintro rfl; exact ⟨⟨_, rfl⟩, by rw [app_pre]⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨j, rfl⟩, hj⟩; rw [app_pre] at hj; omega

theorem equalSplit : IsEqualSplitPayment (I6 hl hk) (prop6Preselected l k) π6 := by
  funext i
  unfold equalSplitPayment π6
  rw [pre_inter]
  split_ifs with h
  · rw [Finset.sum_singleton, supp_pre, cost_pre]; simp
  · simp

theorem costSet_pre : costSet (I6 hl hk) (prop6Preselected l k) = 4 * l := by
  have hinj : Function.Injective (Prop6Project.pre (l := l) (k := k)) := fun a b h => by
    injection h
  have : prop6Preselected l k = Finset.univ.image Prop6Project.pre := by
    ext p; rw [pre_mem, Finset.mem_image]; simp [eq_comm]
  rw [this, costSet, Finset.sum_image fun a _ b _ h => hinj h]
  simp only [cost_pre]
  simp

theorem rebal_const (α L : ℝ) (π b : Fin (8 * l) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * (I6 hl hk).budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced (I6 hl hk) α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨⟨0, by omega⟩, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have h1 : ∑ _i : Fin (8 * l), L' ≤ ∑ i : Fin (8 * l), (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin (8 * l), (π i + b' i) = ∑ i : Fin (8 * l), (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have : (0 : ℝ) < ((8 * l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * l)
  nlinarith

theorem profile : IsPreallocationProfile (I6 hl hk) (prop6Preselected l k) (1 / 2) π6 b6 := by
  refine ⟨by norm_num, ⟨fun i => by unfold π6; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · rw [costSet_pre, sum_low π6 fun i => rfl]
  · apply rebal_const hl hk _ 1
    · intro i; unfold b6; split_ifs <;> norm_num
    · have h := card_high (l := l)
      rw [Finset.card_filter] at h; push_cast at h
      unfold b6
      rw [Finset.sum_congr rfl fun i _ => (by split_ifs <;> first | omega | simp :
        (if i.val < 4 * l then (0 : ℝ) else 1) = if 4 * l ≤ i.val then 1 else 0)]
      rw [h]; show _ = 1 / 2 * (8 * (l : ℝ)); ring
    · intro i; unfold π6 b6; split_ifs <;> norm_num

theorem funds_big : SupporterFunds (I6 hl hk) ⟨prop6Preselected l k, b6⟩ .big = 4 * l := by
  unfold SupporterFunds
  rw [supp_big, Finset.sum_filter]
  dsimp only
  have h := card_high (l := l)
  rw [Finset.card_filter] at h; push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b6; split_ifs <;> first | omega | rfl

theorem funds_common (c : Fin (2 * k)) :
    SupporterFunds (I6 hl hk) ⟨prop6Preselected l k, b6⟩ (.common c) = 0 := by
  unfold SupporterFunds
  rw [supp_common]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_filter] at hi
  show b6 i = 0
  unfold b6; rw [if_pos hi.2]

theorem rate_big : MESRate (I6 hl hk) (I6 hl hk).cost ⟨prop6Preselected l k, b6⟩ .big (1 / (4 * l)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨by positivity, ?_⟩
  rw [cost_big, supp_big]
  have h1 : (1 / (4 * l) : ℝ) * (4 * l) = 1 := by field_simp
  rw [h1]
  have h := card_high (l := l)
  rw [Finset.card_filter] at h; push_cast at h
  rw [Finset.sum_filter, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  unfold b6; split_ifs <;> first | omega | simp

theorem least_big : IsLeastMESRate (I6 hl hk) (I6 hl hk).cost ⟨prop6Preselected l k, b6⟩ .big
    (1 / (4 * l)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨rate_big hl hk, fun q ⟨hq0, hq⟩ => ?_⟩
  by_contra hlt
  push_neg at hlt
  rw [cost_big] at hq
  have hqc : q * (4 * l) < 1 := by
    calc q * (4 * l) < 1 / (4 * l) * (4 * l) := by gcongr
      _ = 1 := by field_simp
  have hle : ∑ i ∈ supporters (I6 hl hk) .big, min (b6 i) (q * (4 * l)) ≤
      ∑ i ∈ supporters (I6 hl hk) .big, q * (4 * l) :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  have hq' : ∑ i ∈ supporters (I6 hl hk) .big, min (b6 i) (q * (4 * l)) = 4 * l := hq
  rw [hq', Finset.sum_const, nsmul_eq_mul, supp_big, card_high (l := l)] at hle
  nlinarith

theorem selects : MESSelects (I6 hl hk) (I6 hl hk).cost ⟨prop6Preselected l k, b6⟩ .big
    (1 / (4 * l)) := by
  refine ⟨⟨?_, ?_⟩, least_big hl hk, fun q σ hq hσ => ?_⟩
  · show Prop6Project.big ∉ prop6Preselected l k
    rw [pre_mem]; rintro ⟨j, hj⟩; cases hj
  · rw [funds_big, cost_big]
  · obtain ⟨hqc, hqf⟩ := hq
    cases q with
    | pre j => exact absurd ((pre_mem l k _).2 ⟨j, rfl⟩) hqc
    | common c =>
      rw [funds_common] at hqf
      exact absurd hqf (not_le.2 ((I6 hl hk).cost_pos _))
    | big => exact (least_big hl hk).2 σ hσ.1

theorem next_rem (i : Fin (8 * l)) :
    (mesNext (I6 hl hk) (I6 hl hk).cost ⟨prop6Preselected l k, b6⟩ .big (1 / (4 * l))).remaining i
      = 0 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  unfold mesNext
  dsimp only
  rw [supp_big, cost_big]
  have h1 : (1 / (4 * l) : ℝ) * (4 * l) = 1 := by field_simp
  rw [h1]
  by_cases h : 4 * l ≤ i.val
  · rw [if_pos (by simp [h])]; unfold b6; rw [if_neg (by omega)]; simp
  · rw [if_neg (by simp [h])]; unfold b6; rw [if_pos (by omega)]

theorem mes : IsCostMESOutcome (I6 hl hk) (prop6Preselected l k) b6 (prop6Outcome l k) := by
  refine ⟨_, MESRun.step _ _ _ _ _ (selects hl hk) rfl (MESRun.refl _), ?_, rfl⟩
  intro p _
  unfold SupporterFunds
  rw [Finset.sum_eq_zero fun i _ => next_rem hl hk i]
  exact (I6 hl hk).cost_pos p

def N6 : Finset (Fin (8 * l)) := Finset.univ.filter fun i => i.val < 4 * l
def T6 : Finset (Prop6Project l k) := Finset.univ.image Prop6Project.common

theorem T6_card : (T6 (l := l) (k := k)).card = 2 * k := by
  unfold T6
  rw [Finset.card_image_of_injective _ (fun a b h => by injection h)]
  simp

theorem costSet_commons (Q : Finset (Prop6Project l k)) (hQ : ∀ p ∈ Q, ∃ c, p = .common c) :
    costSet (I6 hl hk) Q = Q.card * (1 / k) := by
  unfold costSet
  rw [Finset.sum_congr rfl fun p hp => ?_, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨c, rfl⟩ := hQ p hp
  exact cost_common hl hk c

theorem not_ejrk : ¬ EJRk (I6 hl hk) ((1 / 2 : ℝ) / l) k (prop6Outcome l k) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hTc : costSet (I6 hl hk) T6 = 2 := by
    rw [costSet_commons hl hk _ (fun p hp => by
      unfold T6 at hp; rw [Finset.mem_image] at hp; obtain ⟨c, -, rfl⟩ := hp; exact ⟨c, rfl⟩), T6_card]
    push_cast; field_simp
  intro h
  have hcoh : IsCohesive (I6 hl hk) ((1 / 2 : ℝ) / l) N6 T6 := by
    refine ⟨⟨⟨0, by omega⟩, by unfold N6; rw [Finset.mem_filter]; simp; omega⟩, ?_, ?_⟩
    · intro p hp
      unfold T6 at hp; rw [Finset.mem_image] at hp; obtain ⟨c, -, rfl⟩ := hp
      unfold commonApproved; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      unfold N6 at hi; rw [Finset.mem_filter] at hi
      show _ ∈ prop6Approvals l k i
      rw [app_common]; exact hi.2
    · rw [hTc]; unfold N6; rw [card_low (l := l)]
      show (2 : ℝ) ≤ 1 / 2 / l * (4 * l) * (8 * l) / ((8 * l : ℕ) : ℝ)
      push_cast
      field_simp; norm_num
  rcases h N6 T6 hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have : T6 ∩ prop6Outcome l k = ∅ := by
      ext p; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hp; unfold T6 at hp; rw [Finset.mem_image] at hp; obtain ⟨c, -, rfl⟩ := hp
      rw [out_mem]; rintro (h | ⟨j, h⟩) <;> cases h
    rw [this, T6_card] at h1
    simp at h1; push_cast at h1; omega
  · unfold N6 at hi; rw [Finset.mem_filter] at hi
    have hQc : ∀ p ∈ Q, ∃ c, p = .common c := by
      intro p hp
      have := hQ hp
      rw [Finset.mem_sdiff, out_mem] at this
      obtain ⟨-, hno⟩ := this
      cases p with
      | pre j => exact absurd (Or.inr ⟨j, rfl⟩) hno
      | common c => exact ⟨c, rfl⟩
      | big => exact absurd (Or.inl rfl) hno
    have hsat : costSatisfaction (I6 hl hk) i (prop6Outcome l k) = 1 := by
      have : prop6Outcome l k ∩ (I6 hl hk).approvals i = {Prop6Project.pre ⟨i.val, hi.2⟩} := by
        ext p; rw [Finset.mem_inter, out_mem, Finset.mem_singleton]
        show _ ∧ p ∈ prop6Approvals l k i ↔ _
        constructor
        · rintro ⟨h | ⟨j, rfl⟩, hp⟩
          · subst h; rw [app_big] at hp; omega
          · rw [app_pre] at hp; congr 1; ext; exact hp.symm
        · rintro rfl; exact ⟨Or.inr ⟨_, rfl⟩, by rw [app_pre]⟩
      rw [costSatisfaction, this, costSet, Finset.sum_singleton, cost_pre]
    rw [hTc, hsat, costSet_commons hl hk Q hQc] at hlt
    have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
    have : (Q.card : ℝ) * (1 / k) ≤ 1 := by
      rw [mul_one_div, div_le_one hk']; exact this
    linarith


theorem minshare : IsMinimumVoterBudgetShare (I6 hl hk) (π6 (l := l)) (b6 (l := l)) 1 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨1, ⟨fun i => ?_, ⟨⟨0, by omega⟩, ?_⟩⟩, ?_⟩
  · unfold π6 b6; split_ifs <;> norm_num
  · show (if (0 : ℕ) < 4 * l then (1 : ℝ) else 0) + (if (0 : ℕ) < 4 * l then 0 else 1) = 1
    rw [if_pos (by omega), if_pos (by omega)]; norm_num
  · show (1 : ℝ) = 1 * ((8 * l : ℕ) : ℝ) / (8 * l)
    push_cast; field_simp

end MSProp6

theorem ejrk_mono {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : α ≤ α') (k : ℕ) (Pstar : Finset P)
    (h : EJRk I α' k Pstar) : EJRk I α k Pstar := by
  intro N' T ⟨hne, hsub, hc⟩
  apply h N' T ⟨hne, hsub, le_trans hc ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hB := I.budget_pos
  apply div_le_div_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_right _ hB.le
  exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 0 < θ) (k : ℕ) (hk : 0 < k) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJRk I (αE * θ) k Pstar := by
  intro h
  set l : ℕ := ⌈1 / θ⌉₊ + 1 with hl_def
  have hl : 0 < l := by omega
  have hlr : (1 : ℝ) / θ < l := by
    rw [hl_def]; push_cast
    have := Nat.le_ceil (1 / θ); linarith
  have hθl : (1 / 2 : ℝ) / l ≤ 1 * θ := by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    rw [div_lt_iff₀ hθ] at hlr
    rw [div_le_iff₀ hl']; nlinarith
  have h1 := h (MSProp6.I6 hl hk) (prop6Preselected l k) (prop6Outcome l k) (1 / 2) 1
    MSProp6.π6 MSProp6.b6 (MSProp6.equalSplit hl hk) (MSProp6.profile hl hk)
    (MSProp6.minshare hl hk) (MSProp6.mes hl hk)
  exact MSProp6.not_ejrk hl hk (ejrk_mono _ _ _ hθl k _ h1)
