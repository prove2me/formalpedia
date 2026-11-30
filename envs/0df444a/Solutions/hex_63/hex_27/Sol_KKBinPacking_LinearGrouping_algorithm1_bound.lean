-- Prove2me | solution 1 for KKBinPacking.LinearGrouping.algorithm1_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:08.581228+00:00
-- url     : https://prove2.me/submissions/a49ca749-da07-4b98-9aa7-2cda2d6b352f

import Definitions.hex_f4.hex_24.Def_KKBinPacking_LinearGrouping_Algorithm1
import Theorems.hex_5b.hex_c0.Thm_KKBinPacking_LinearGrouping_alg1_card_PJ_le
import Theorems.hex_02.hex_f7.Thm_KKBinPacking_LinearGrouping_anyFit_card_le
open KKBinPacking.LinearGrouping KKBinPacking.Shared

namespace KKAuxC

theorem toChunks_go_eq {α : Type*} (k : ℕ) (xs : List α) (a : Array α) (b : Array (List α))
    (ha0 : 0 < a.size) (hak : a.size ≤ k) :
    List.toChunks.go k xs a b =
      b.toList ++ (a.toList ++ xs.take (k - a.size)) :: List.toChunks k (xs.drop (k - a.size)) := by
  induction xs generalizing a b with
  | nil => simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    rw [List.toChunks.go]
    split
    · rename_i hh
      have hae : a.size = k := by simpa using hh
      have h1 := ih ((Array.mkEmpty k).push x) (b.push a.toList) (by simp) (by
        simp; omega)
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 := ih #[x] #[] (by simp) (by simp)
      simp only [hae, Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil]
      have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
        simp [List.toChunks]
      rw [h3, h2]
      simp
    · rename_i hh
      have hlt : a.size < k := by
        have : a.size ≠ k := by simpa using hh
        omega
      have h1 := ih (a.push x) b (by simp) (by simp; omega)
      rw [h1]
      have e1 : k - (a.push x).size = k - a.size - 1 := by simp; omega
      rw [e1]
      obtain ⟨j, hj⟩ : ∃ j, k - a.size = j + 1 := ⟨k - a.size - 1, by omega⟩
      rw [hj]
      simp

theorem toChunks_cons {α : Type*} (k : ℕ) (hk : 0 < k) (x : α) (xs : List α) :
    List.toChunks k (x :: xs) = ((x :: xs).take k) :: List.toChunks k ((x :: xs).drop k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
    simp [List.toChunks]
  rw [h3, toChunks_go_eq _ _ _ _ (by simp) (by simp)]
  simp

theorem toChunks_of_ne_nil {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l ≠ []) :
    List.toChunks k l = (l.take k) :: List.toChunks k (l.drop k) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact toChunks_cons k hk x xs

theorem toChunks_nil {α : Type*} (k : ℕ) : List.toChunks k ([] : List α) = [] := by
  cases k <;> simp [List.toChunks]

theorem toChunks_of_length_le {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l.length ≤ k) :
    List.toChunks k l = if l = [] then [] else [l] := by
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk l h, List.take_of_length_le hl, List.drop_of_length_le hl, toChunks_nil]
    simp [h]

/-- The first group. -/
theorem linGroup_snd_eq (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    (linGroup k I).2 = (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) := by
  unfold linGroup linGroups
  by_cases h : I.sort (· ≥ ·) = []
  · rw [h]; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk _ h]; simp

theorem card_linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    Multiset.card (linGroup k I).2 ≤ k := by
  rw [linGroup_snd_eq k hk]
  simp

theorem linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) : (linGroup k I).2 ≤ I := by
  rw [linGroup_snd_eq k hk]
  calc (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) ≤ ((I.sort (· ≥ ·) : List ℝ) : Multiset ℝ) :=
        Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    _ = I := Multiset.sort_eq _ _

/-- The rest groups of a list, rounded. -/
noncomputable def restK (k : ℕ) (l : List ℝ) : Multiset ℝ :=
  (((List.toChunks k l).drop 1).map roundUpGroup).sum

theorem restK_eq (k : ℕ) (hk : 0 < k) (l : List ℝ) :
    restK k l = if l.drop k = [] then 0 else
      roundUpGroup ((l.drop k).take k) + restK k (l.drop k) := by
  unfold restK
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  rw [toChunks_of_ne_nil k hk l h]
  by_cases h2 : l.drop k = []
  · rw [h2]; simp [toChunks_nil]
  · rw [if_neg h2, toChunks_of_ne_nil k hk _ h2]
    simp

noncomputable def light (a : ℝ) (P : Multiset (Multiset ℝ)) : ℕ :=
  (P.filter (fun b => b.sum ≤ a)).card

theorem size_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ))
    (hP : IsPacking I P) : SIZE I ≤ (P.card : ℝ) := by
  have hh (Q : Multiset (Multiset ℝ)) : (∀ b ∈ Q,b.sum ≤ 1) → (Q.map Multiset.sum).sum ≤ (Q.card : ℝ) := by
    induction Q using Multiset.induction_on with
    | empty => simp
    | @cons b Q ih =>
      intro h
      have hb:=h b (by simp)
      have hQ:=ih (fun a ha => h a (by simp [ha]))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith
  rw [SIZE,← hP.1,Multiset.sum_join]
  exact hh P hP.2


theorem light_cons (a : ℝ) (b : Multiset ℝ) (P : Multiset (Multiset ℝ)) :
    light a (b ::ₘ P)=(if b.sum ≤ a then 1 else 0)+light a P := by
  by_cases hh : b.sum ≤ a <;> simp [light,hh,add_comm]

theorem light_add (a : ℝ) (P Q : Multiset (Multiset ℝ)) :
    light a (P+Q)=light a P+light a Q := by simp [light]

theorem light_singleton_le (a : ℝ) (b : Multiset ℝ) : light a ({b} : Multiset (Multiset ℝ)) ≤ 1 := by
  simpa [light] using Multiset.card_le_card (Multiset.filter_le (fun c : Multiset ℝ => c.sum ≤ a) ({b} : Multiset (Multiset ℝ)))

theorem light_into (a p : ℝ) (hp : 0 ≤ p) (P : Multiset (Multiset ℝ))
    (b : Multiset ℝ) (hb : b ∈ P) : light a (P.erase b+{p ::ₘ b}) ≤ light a P := by
  classical
  have he:=congrArg (light a) (Multiset.cons_erase hb)
  rw [light_cons] at he
  rw [light_add]
  have hi : light a ({p ::ₘ b} : Multiset (Multiset ℝ)) ≤ if b.sum ≤ a then 1 else 0 := by
    by_cases hh : b.sum ≤ a
    · simp only [hh,ite_true]
      exact light_singleton_le a (p ::ₘ b)
    · have hh2 : ¬p+b.sum ≤ a := by linarith
      simp [light,hh]
      exact lt_of_not_ge hh2
  omega

theorem anyFit_join (P S Q) (h : AnyFit P S Q) : Q.join=P.join+S := by
  induction h with
  | done P => simp
  | intoBin P S Q p b hp hb hfit hrun ih =>
    have hbj : b+(P.erase b).join=P.join := by
      simpa only [Multiset.join_cons] using congrArg Multiset.join (Multiset.cons_erase hb)
    have hpj : ({p} : Multiset ℝ)+S.erase p=S := by
      simpa only [Multiset.singleton_add] using Multiset.cons_erase hp
    calc
      Q.join = (P.erase b+{p ::ₘ b}).join+S.erase p := ih
      _ = (b+(P.erase b).join)+({p}+S.erase p) := by
        simp only [Multiset.join_add,Multiset.join_cons,Multiset.join_zero,add_zero]
        simp only [Multiset.singleton_join]
        rw [← Multiset.singleton_add]
        ac_rfl
      _ = _ := by rw [hbj,hpj]
  | newBin P S Q p hp hfit hrun ih =>
    have hpj : ({p} : Multiset ℝ)+S.erase p=S := by
      simpa only [Multiset.singleton_add] using Multiset.cons_erase hp
    calc
      Q.join = (P+{{p}}).join+S.erase p := ih
      _ = P.join+({p}+S.erase p) := by simp [add_assoc]
      _ = _ := by rw [hpj]

theorem anyFit_capacity (P S Q) (h : AnyFit P S Q)
    (hP : ∀ b ∈ P,b.sum ≤ 1) (hS : ∀ p ∈ S,p ≤ 1) : ∀ b ∈ Q,b.sum ≤ 1 := by
  induction h with
  | done P => exact hP
  | intoBin P S Q p b hp hb hfit hrun ih =>
    apply ih
    · intro c hc
      rcases Multiset.mem_add.mp hc with hc|hc
      · exact hP c (Multiset.mem_of_mem_erase hc)
      · have he : c=p ::ₘ b := by simpa using hc
        rw [he,Multiset.sum_cons]
        linarith
    · intro a ha
      exact hS a (Multiset.mem_of_mem_erase ha)
  | newBin P S Q p hp hfit hrun ih =>
    apply ih
    · intro c hc
      rcases Multiset.mem_add.mp hc with hc|hc
      · exact hP c hc
      · have he : c={p} := by simpa using hc
        simpa only [he,Multiset.sum_singleton] using hS p hp
    · intro a ha
      exact hS a (Multiset.mem_of_mem_erase ha)

theorem heavy_card_bound (a α : ℝ) (hα : 0 ≤ α) (hprod : 1 ≤ α*a)
    (P : Multiset (Multiset ℝ)) (hP : ∀ b ∈ P,0 ≤ b.sum) :
    (P.card : ℝ) ≤ α*(P.map Multiset.sum).sum+(light a P : ℝ) := by
  induction P using Multiset.induction_on with
  | empty => simp [light]
  | @cons b P ih =>
    have hb:=hP b (by simp)
    have hh:=ih (fun c hc => hP c (by simp [hc]))
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,light_cons]
    by_cases hl : b.sum ≤ a
    · simp only [hl,ite_true,Nat.cast_add,Nat.cast_one]
      nlinarith [mul_nonneg hα hb]
    · have hmul:=mul_le_mul_of_nonneg_left (le_of_not_ge hl) hα
      simp only [hl,ite_false,zero_add,Nat.cast_add,Nat.cast_one]
      nlinarith


theorem light_half_newBin (P : Multiset (Multiset ℝ)) (p : ℝ) (hfit : ∀ b ∈ P, 1 < b.sum + p) :
    light (1/2) (P + {{p}}) ≤ max 1 (light (1/2) P) := by
  rw [light_add]
  by_cases hp : p ≤ 1/2
  · have hzero : light (1/2) P = 0 := by
      apply Multiset.card_eq_zero.mpr
      apply Multiset.filter_eq_nil.mpr
      intro b hb
      have := hfit b hb
      linarith
    rw [hzero]
    have := light_singleton_le (1/2) ({p} : Multiset ℝ)
    omega
  · have : light (1/2) ({{p}} : Multiset (Multiset ℝ)) = 0 := by
      simp [light]; linarith
    rw [this]; omega

theorem anyFit_light_half (P S Q) (h : AnyFit P S Q) (hS : ∀ p ∈ S, 0 ≤ p) :
    light (1/2) Q ≤ max 1 (light (1/2) P) := by
  induction h with
  | done P => exact le_max_right _ _
  | intoBin P S Q p b hp hb hfit hrun ih =>
    have hh := ih (fun a ha => hS a (Multiset.mem_of_mem_erase ha))
    exact hh.trans (max_le_max le_rfl (light_into _ p (hS p hp) P b hb))
  | newBin P S Q p hp hfit hrun ih =>
    have hh := ih (fun a ha => hS a (Multiset.mem_of_mem_erase ha))
    have := light_half_newBin P p hfit
    omega

theorem opt_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    OPT I ≤ Multiset.card P :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem singletons_packing (I : Multiset ℝ) (hI : IsInstance I) :
    IsPacking I (I.map (fun a => ({a} : Multiset ℝ))) := by
  refine ⟨?_, ?_⟩
  · induction I using Multiset.induction_on with
    | empty => simp
    | cons a I ih =>
      simpa [Multiset.map_cons, Multiset.join_cons] using
        congrArg (fun J => a ::ₘ J) (ih (fun b hb => hI b (by simp [hb])))
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    simpa using (hI a ha).2.le

theorem opt_le_n (I : Multiset ℝ) (hI : IsInstance I) : OPT I ≤ numPieces I := by
  have := opt_le_card I _ (singletons_packing I hI)
  simpa [numPieces] using this

theorem opt_attained (I : Multiset ℝ) (hI : IsInstance I) :
    ∃ P, IsPacking I P ∧ Multiset.card P = OPT I := by
  have hn : Set.Nonempty {B : ℕ | ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧ Multiset.card P = B} :=
    ⟨_, _, singletons_packing I hI, rfl⟩
  exact Nat.sInf_mem hn

theorem size_le_opt (I : Multiset ℝ) (hI : IsInstance I) : SIZE I ≤ (OPT I : ℝ) := by
  obtain ⟨P, hP, hcard⟩ := opt_attained I hI
  simpa only [hcard] using size_le_card I P hP

theorem bin_nonneg (I : Multiset ℝ) (hI : IsInstance I)
    (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) (b : Multiset ℝ) (hb : b ∈ P) :
    0 ≤ b.sum := by
  apply Multiset.sum_nonneg
  intro a ha
  exact (hI a (by rw [← hP.1]; exact Multiset.mem_join.mpr ⟨b, hb, ha⟩)).1.le

theorem sum_le_of_rel {b b' : Multiset ℝ} (h : Multiset.Rel (· ≤ ·) b b') : b.sum ≤ b'.sum := by
  induction h with
  | zero => simp
  | cons hab _ ih => simp only [Multiset.sum_cons]; linarith

theorem k_zero_J (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hk : alg1k ε I = 0) : alg1J ε I = 0 := by
  unfold alg1k at hk
  rw [Nat.ceil_eq_zero] at hk
  have h1 : ((numPieces (alg1J ε I) : ℕ) : ℝ) ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < (numPieces (alg1J ε I) : ℝ) * ε ^ 2 := by positivity
    linarith
  have h2 : numPieces (alg1J ε I) = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
  exact Multiset.card_eq_zero.mp h2

theorem K'_le_J (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) : alg1K' ε I ≤ alg1J ε I := by
  by_cases hk : alg1k ε I = 0
  · have hJ := k_zero_J ε hε I hk
    have : alg1K' ε I = 0 := by
      unfold alg1K' linGroup linGroups; rw [hJ]; simp [toChunks_nil]
    rw [this]; exact Multiset.zero_le _
  · exact linGroup_snd_le _ (Nat.pos_of_ne_zero hk) _

theorem PJ_packing (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I) (tr : Alg1Trace ε I) :
    IsPacking (alg1J ε I) tr.PJ := by
  refine ⟨tr.PJ_join, fun b hb => ?_⟩
  obtain ⟨b', hb', hbb'⟩ := Multiset.exists_mem_of_rel_of_mem tr.PJ_reduce hb
  refine (sum_le_of_rel hbb').trans ?_
  rcases Multiset.mem_add.mp hb' with h | h
  · exact tr.PK_packing.2 b' h
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp h
    have := hI p (Multiset.mem_of_mem_filter (Multiset.mem_of_le (K'_le_J ε hε I) hp))
    simpa using this.2.le

theorem K_eq_zero_of_len (ε : ℝ) (I : Multiset ℝ)
    (hlen : Multiset.card (alg1J ε I) ≤ alg1k ε I) : alg1K ε I = 0 := by
  show restK (alg1k ε I) ((alg1J ε I).sort (· ≥ ·)) = 0
  have hl : ((alg1J ε I).sort (· ≥ ·)).length ≤ alg1k ε I := by simpa using hlen
  by_cases hk : alg1k ε I = 0
  · have : (alg1J ε I).sort (· ≥ ·) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; simp [restK, toChunks_nil]
  · rw [restK_eq _ (Nat.pos_of_ne_zero hk), if_pos (List.drop_eq_nil_of_le hl)]

theorem PK_zero_of_K_zero (ε : ℝ) (I : Multiset ℝ) (tr : Alg1Trace ε I) (hK : alg1K ε I = 0) :
    tr.PK = 0 := by
  have hsupp : tr.x.support = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    have h := tr.x_basic.1.1 c hc
    rw [hK] at h
    obtain ⟨hc0, hmem, _⟩ := h
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hc0
    simpa using hmem t ht
  have h1 := tr.PK_card
  have hcost : lpCost tr.x = 0 := by unfold lpCost; rw [hsupp]; simp
  have hm : numSizes (alg1K ε I) = 0 := by rw [hK]; simp [numSizes]
  rw [hcost, hm] at h1
  have : Multiset.card tr.PK = 0 := by
    have : (Multiset.card tr.PK : ℝ) < 1 := by push_cast at h1; linarith
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
  exact Multiset.card_eq_zero.mp this

theorem arith_case_small (ε n O c : ℝ) (hε : 0 < ε) (hO : 0 ≤ O) (hOn : O ≤ n)
    (g : ℝ) (hg : g = 2 * max (1 / n) (ε / 2)) (hn : 0 < n ∨ n = 0) :
    (1 + g) * O + 1 ≤ (1 + 2 * ε) * O + c + 3 ∨ c < 0 := by
  by_cases hc : 0 ≤ c
  · left
    rcases le_total (1 / n) (ε / 2) with h | h
    · rw [max_eq_right h] at hg; subst hg; nlinarith
    · rw [max_eq_left h] at hg; subst hg
      rcases hn with hn | hn
      · have : 2 * (1 / n) * O ≤ 2 := by
          rw [show 2 * (1 / n) * O = 2 * (O / n) by ring]
          have : O / n ≤ 1 := (div_le_one hn).mpr hOn
          linarith
        nlinarith
      · subst hn; simp at h ⊢; nlinarith
  · right; linarith

end KKAuxC

open KKAuxC in
theorem solution (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I)
    (P : Multiset (Multiset ℝ)) (hP : Alg1Run ε I P) :
    IsPacking I P ∧
      (Multiset.card P : ℝ) ≤ (1 + 2 * ε) * (OPT I : ℝ) + 1 / (2 * ε ^ 2) + 3 := by
  obtain ⟨tr, rfl⟩ := hP
  set h := alg1Threshold ε I with hh
  have hPJ := PJ_packing ε hε I hI tr
  have hdisc : ∀ p ∈ alg1Discarded ε I, 0 ≤ p ∧ p ≤ 1 := fun p hp =>
    ⟨(hI p (Multiset.mem_of_mem_filter hp)).1.le, (hI p (Multiset.mem_of_mem_filter hp)).2.le⟩
  have hpack : IsPacking I tr.P := by
    constructor
    · rw [anyFit_join _ _ _ tr.P_insert, hPJ.1]
      unfold alg1J alg1Discarded
      simpa only [not_lt] using Multiset.filter_add_not (fun x => alg1Threshold ε I < x) I
    · exact anyFit_capacity _ _ _ tr.P_insert hPJ.2 (fun p hp => (hdisc p hp).2)
  refine ⟨hpack, ?_⟩
  have hPJc := alg1_card_PJ_le ε hε I hI tr
  have hO0 : (0 : ℝ) ≤ OPT I := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (2 * ε ^ 2) := by positivity
  have hOn : (OPT I : ℝ) ≤ numPieces I := by exact_mod_cast opt_le_n I hI
  have hεh : ε / 2 ≤ h := le_max_right _ _
  by_cases hsmall : h ≤ 1 / 2
  · have hg0 : 0 < 2 * h := by linarith
    have hg1 : 2 * h ≤ 1 := by linarith
    have e : 2 * h / 2 = h := by ring
    have hA := anyFit_card_le I hI (2 * h) hg0 hg1 tr.PJ (by rw [e]; exact hPJ)
      tr.P (by rw [e]; exact tr.P_insert)
    have hn : 0 < (numPieces I : ℝ) ∨ (numPieces I : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (numPieces I) with h0 | h0
      · right; exact_mod_cast h0
      · left; exact_mod_cast h0
    rcases arith_case_small ε (numPieces I) (OPT I) (1 / (2 * ε ^ 2)) hε hO0 hOn (2 * h) rfl hn with
      hb | hb
    · rcases le_max_iff.mp hA with h1 | h1
      · linarith
      · linarith
    · linarith
  · push Not at hsmall
    -- threshold > 1/2: either n = 1 or ε > 1
    have hcase : (numPieces I = 1) ∨ 1 < ε := by
      by_cases he : 1 < ε
      · right; exact he
      · left
        have h1 : 1 / 2 < 1 / (numPieces I : ℝ) := by
          rcases le_total (1 / (numPieces I : ℝ)) (ε / 2) with h2 | h2
          · have : h = ε / 2 := max_eq_right h2
            linarith
          · have : h = 1 / (numPieces I : ℝ) := max_eq_left h2
            linarith
        have hpos : 0 < (numPieces I : ℝ) := by
          by_contra hc
          have : (numPieces I : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
          rw [this] at h1; norm_num at h1
        have h3 : (numPieces I : ℝ) < 2 := by
          rw [div_lt_div_iff₀ (by norm_num) hpos] at h1; linarith
        have : numPieces I < 2 := by exact_mod_cast h3
        have : 0 < numPieces I := by exact_mod_cast hpos
        omega
    have hlen : Multiset.card (alg1J ε I) ≤ alg1k ε I := by
      rcases hcase with h1 | h1
      · have : alg1J ε I = 0 := by
          apply Multiset.filter_eq_nil.mpr
          intro x hx
          have hx1 := (hI x hx).2
          have : 1 ≤ h := by
            calc (1 : ℝ) = 1 / (numPieces I : ℝ) := by rw [h1]; simp
              _ ≤ h := le_max_left _ _
          linarith
        rw [this]; simp
      · unfold alg1k
        have : (Multiset.card (alg1J ε I) : ℝ) ≤ (numPieces (alg1J ε I) : ℝ) * ε ^ 2 := by
          have : (1 : ℝ) ≤ ε ^ 2 := by nlinarith
          have h0 : (0 : ℝ) ≤ Multiset.card (alg1J ε I) := Nat.cast_nonneg _
          unfold numPieces; nlinarith
        exact_mod_cast this.trans (Nat.le_ceil _)
    have hK := K_eq_zero_of_len ε I hlen
    have hPK := PK_zero_of_K_zero ε I tr hK
    have hlight0 : light (1/2) tr.PJ = 0 := by
      apply Multiset.card_eq_zero.mpr
      apply Multiset.filter_eq_nil.mpr
      intro b hb
      obtain ⟨b', hb', hbb'⟩ := Multiset.exists_mem_of_rel_of_mem tr.PJ_reduce hb
      rw [hPK, zero_add] at hb'
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hb'
      have hcard : Multiset.card b = 1 := by simpa using Multiset.card_eq_card_of_rel hbb'
      obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp hcard
      have hq : q ∈ alg1J ε I := by rw [← tr.PJ_join]; exact Multiset.mem_join.mpr ⟨_, hb, by simp⟩
      have := (Multiset.mem_filter.mp hq).2
      simp; linarith
    have hL := anyFit_light_half _ _ _ tr.P_insert (fun p hp => (hdisc p hp).1)
    rw [hlight0] at hL
    have hL1 : (light (1/2) tr.P : ℝ) ≤ 1 := by exact_mod_cast (show light (1/2) tr.P ≤ 1 by simpa using hL)
    have hc := heavy_card_bound (1/2) 2 (by norm_num) (by norm_num) tr.P
      (fun b hb => bin_nonneg I hI tr.P hpack b hb)
    have hsum : (tr.P.map Multiset.sum).sum = SIZE I := by rw [← Multiset.sum_join, hpack.1]; rfl
    rw [hsum] at hc
    have hS := size_le_opt I hI
    rcases hcase with h1 | h1
    · have : (OPT I : ℝ) ≤ 1 := by rw [h1] at hOn; simpa using hOn
      nlinarith
    · nlinarith
