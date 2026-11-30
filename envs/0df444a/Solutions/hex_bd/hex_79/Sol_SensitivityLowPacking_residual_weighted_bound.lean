-- Prove2me | solution 1 for SensitivityLowPacking.residual_weighted_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:21:18.056054+00:00
-- url     : https://prove2.me/submissions/4340fb5d-99d2-49bc-b218-45b549c90ac9

import Definitions.hex_f5.hex_02.Def_Sensitivity214439_PairedSemantic_Solutions_LowPackingCliqueBounds
import Definitions.hex_2f.hex_4c.Def_Sensitivity214439_PairedSemantic_Solutions_LowPackingColorCover
import Definitions.hex_83.hex_87.Def_Sensitivity214439_PairedSemantic_Solutions_LowPackingResidual
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

namespace SensitivityLowPacking
end SensitivityLowPacking
namespace SensitivityPseudoforest
end SensitivityPseudoforest


/-! Conditioning a low packing on a partial assignment preserves exact guard budgets. -/
open SensitivityLowPacking
open scoped Classical BigOperators
open SensitivityPseudoforest
set_option autoImplicit false
variable {V : Type} [DecidableEq V]


open Classical in
theorem dcover {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v) (dem : V → ℕ) (n : ℕ) :
    ∀ s : Finset V, s.card = n → (∀ v ∈ s, (s.filter (R v)).card ≤ 1) → (∀ v ∈ s, dem v ≤ 3) →
      (∀ v ∈ s, ∀ w ∈ s, R v w → dem v = 1 ∧ dem w ≤ 2) →
      ∃ col : V → Finset (Fin 3), (∀ v ∈ s, (col v).card = dem v) ∧
        (∀ v ∈ s, ∀ w ∈ s, R v w → Disjoint (col v) (col w)) := by
  induction n with
  | zero =>
    intro s hs _ _ _
    rw [Finset.card_eq_zero] at hs; subst hs
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ n ih =>
    intro s hs hout h3 hedge
    have huniq : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R a c → b = c := by
      intro a ha b hb c hc h1 h2
      exact Finset.card_le_one.1 (hout a ha) b (Finset.mem_filter.2 ⟨hb, h1⟩) c (Finset.mem_filter.2 ⟨hc, h2⟩)
    have hrec : ∀ v ∈ s, ∃ col : V → Finset (Fin 3), (∀ a ∈ s.erase v, (col a).card = dem a) ∧
        (∀ a ∈ s.erase v, ∀ b ∈ s.erase v, R a b → Disjoint (col a) (col b)) := by
      intro v hv
      refine ih _ (by rw [Finset.card_erase_of_mem hv]; omega) ?_ (fun a ha => h3 a (Finset.mem_of_mem_erase ha))
        (fun a ha b hb => hedge a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      intro a ha
      refine le_trans (Finset.card_le_card ?_) (hout a (Finset.mem_of_mem_erase ha))
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    -- extend a colouring of s.erase v by a palette at v
    have ext : ∀ v ∈ s, ∀ col : V → Finset (Fin 3), (∀ a ∈ s.erase v, (col a).card = dem a) →
        (∀ a ∈ s.erase v, ∀ b ∈ s.erase v, R a b → Disjoint (col a) (col b)) →
        ∀ p : Finset (Fin 3), p.card = dem v → (∀ a ∈ s, R v a ∨ R a v → Disjoint p (col a)) →
        ∃ col : V → Finset (Fin 3), (∀ v ∈ s, (col v).card = dem v) ∧
          (∀ v ∈ s, ∀ w ∈ s, R v w → Disjoint (col v) (col w)) := by
      intro v hv col hc hp p hpc hpd
      refine ⟨Function.update col v p, ?_, ?_⟩
      · intro a ha
        by_cases h : a = v
        · subst h; rw [Function.update_self]; exact hpc
        · rw [Function.update_of_ne h]; exact hc a (Finset.mem_erase.2 ⟨h, ha⟩)
      · intro a ha b hb hab
        by_cases h1 : a = v
        · have h2 : b ≠ v := fun e => hirr v (by rw [h1, e] at hab; exact hab)
          rw [h1, Function.update_self, Function.update_of_ne h2]
          exact hpd b hb (Or.inl (h1 ▸ hab))
        by_cases h2 : b = v
        · rw [h2, Function.update_self, Function.update_of_ne h1]
          exact (hpd a ha (Or.inr (h2 ▸ hab))).symm
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hp a (Finset.mem_erase.2 ⟨h1, ha⟩) b (Finset.mem_erase.2 ⟨h2, hb⟩) hab
    by_cases hsrc : ∃ v ∈ s, ∀ w ∈ s, ¬ R w v
    · obtain ⟨v, hv, hsource⟩ := hsrc
      obtain ⟨col, hc, hp⟩ := hrec v hv
      by_cases hsk : ∀ w ∈ s, ¬ R v w
      · obtain ⟨p, _, hpc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 3))) (n := dem v) (by simpa using h3 v hv)
        refine ext v hv col hc hp p hpc (fun a ha h => ?_)
        rcases h with h | h
        · exact absurd h (hsk a ha)
        · exact absurd h (hsource a ha)
      · push Not at hsk
        obtain ⟨w, hw, hvw⟩ := hsk
        have hwv : w ≠ v := fun e => hirr v (e ▸ hvw)
        have hwe : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
        have h2 : (col w).card ≤ 2 := by rw [hc w hwe]; exact (hedge v hv w hw hvw).2
        have : ∃ c : Fin 3, c ∉ col w := by
          by_contra hcc
          push Not at hcc
          have : (Finset.univ : Finset (Fin 3)) ⊆ col w := fun c _ => hcc c
          have := Finset.card_le_card this
          simp at this; omega
        obtain ⟨c, hcw⟩ := this
        refine ext v hv col hc hp {c} (by rw [(hedge v hv w hw hvw).1]; rfl) (fun a ha h => ?_)
        rcases h with h | h
        · have : a = w := huniq v hv a ha w hw h hvw
          rw [this]; exact Finset.disjoint_singleton_left.2 hcw
        · exact absurd h (hsource a ha)
    · push Not at hsrc
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      have hsum : ∑ a ∈ s, (s.filter (R a)).card = ∑ b ∈ s, (s.filter (fun a => R a b)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have hin1 : ∀ b ∈ s, 1 ≤ (s.filter (fun a => R a b)).card := by
        intro b hb
        obtain ⟨a, ha, h⟩ := hsrc b hb
        exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
      have hle : ∑ a ∈ s, (s.filter (R a)).card ≤ ∑ a ∈ s, 1 := Finset.sum_le_sum (fun a ha => hout a ha)
      have hinex : ∀ b ∈ s, (s.filter (fun a => R a b)).card = 1 := by
        intro b hb
        by_contra hc
        have : ∑ a ∈ s, 1 < ∑ b ∈ s, (s.filter (fun a => R a b)).card :=
          Finset.sum_lt_sum hin1 ⟨b, hb, by have := hin1 b hb; omega⟩
        omega
      have houtex : ∀ a ∈ s, ∃ b ∈ s, R a b := by
        intro a ha
        by_contra hc
        push Not at hc
        have h0 : (s.filter (R a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hc
        have : ∑ a ∈ s, (s.filter (R a)).card < ∑ a ∈ s, 1 :=
          Finset.sum_lt_sum (fun a ha => hout a ha) ⟨a, ha, by omega⟩
        have h2 : ∑ a ∈ s, 1 ≤ ∑ b ∈ s, (s.filter (fun a => R a b)).card := Finset.sum_le_sum hin1
        omega
      have hdem1 : ∀ a ∈ s, dem a = 1 := by
        intro a ha
        obtain ⟨b, hb, hab⟩ := houtex a ha
        exact (hedge a ha b hb hab).1
      obtain ⟨u, hu, huv⟩ := hsrc v hv
      obtain ⟨w, hw, hvw⟩ := houtex v hv
      have huv' : u ≠ v := fun e => hirr v (by rw [e] at huv; exact huv)
      have hwv : w ≠ v := fun e => hirr v (by rw [e] at hvw; exact hvw)
      obtain ⟨col, hc, hp⟩ := hrec v hv
      have : ∃ c : Fin 3, c ∉ col u ∧ c ∉ col w := by
        have h1 : (col u).card = 1 := by rw [hc u (Finset.mem_erase.2 ⟨huv', hu⟩), hdem1 u hu]
        have h2 : (col w).card = 1 := by rw [hc w (Finset.mem_erase.2 ⟨hwv, hw⟩), hdem1 w hw]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h2
        rw [ha, hb]
        have : ∀ a b : Fin 3, ∃ c : Fin 3, c ∉ ({a} : Finset (Fin 3)) ∧ c ∉ ({b} : Finset (Fin 3)) := by decide
        exact this a b
      obtain ⟨c, hcu, hcw⟩ := this
      refine ext v hv col hc hp {c} (by rw [hdem1 v hv]; rfl) (fun a ha h => ?_)
      rw [Finset.disjoint_singleton_left]
      rcases h with h | h
      · rw [huniq v hv a ha w hw h hvw]; exact hcw
      · have : a = u := Finset.card_le_one.1 (le_of_eq (hinex v hv)) a
          (Finset.mem_filter.2 ⟨ha, h⟩) u (Finset.mem_filter.2 ⟨hu, huv⟩)
        rw [this]; exact hcu

theorem epc {V : Type} [DecidableEq V] (D : V → V → Prop) (vertices zeros : Finset V)
    (count base : V → ℕ) (hirr : ∀ v, ¬D v v)
    (hbudget : ∀ v ∈ vertices, 0 < count v →
      count v + 2 * (base v + weightedOut D vertices count v) ≤ 3)
    (hzsmall : ∀ v ∈ zeros, count v ≤ 2)
    (hz : ∀ v ∈ zeros, base v + weightedOut D vertices count v = 0) :
    ∃ colors : V → Finset (Fin 3),
      (∀ v ∈ Support vertices count, ∀ w ∈ Support vertices count,
        D v w → Disjoint (colors v) (colors w)) ∧
      (∀ v ∈ Support vertices count,
        2 * (count v + if v ∈ zeros then 1 else 0) ≤ (colors v).card * packingWeight base v) := by
  classical
  set S := Support vertices count with hS
  have hmem : ∀ v ∈ S, v ∈ vertices ∧ 0 < count v := fun v hv => by
    rw [hS] at hv; unfold Support at hv; exact Finset.mem_filter.1 hv
  let dem : V → ℕ := fun v => if base v = 0 then count v + (if v ∈ zeros then 1 else 0) else 2
  have hwo : ∀ v ∈ S, (∑ w ∈ S.filter (D v), count w) ≤ weightedOut D vertices count v := by
    intro v _
    unfold weightedOut
    apply Finset.sum_le_sum_of_subset
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨(hmem w hw.1).1, hw.2⟩
  have hcard : ∀ v ∈ S, (S.filter (D v)).card ≤ weightedOut D vertices count v := by
    intro v hv
    refine le_trans ?_ (hwo v hv)
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun w hw => (hmem w (Finset.mem_filter.1 hw).1).2)
  have hdem3 : ∀ v ∈ S, dem v ≤ 3 := by
    intro v hv
    have h := hbudget v (hmem v hv).1 (hmem v hv).2
    show (if base v = 0 then count v + (if v ∈ zeros then 1 else 0) else 2) ≤ 3
    split_ifs with h1 h2
    · have := hzsmall v h2; omega
    · omega
    · omega
  obtain ⟨col, hc, hd⟩ := dcover D hirr dem S.card S rfl (by
      intro v hv
      have h := hbudget v (hmem v hv).1 (hmem v hv).2
      have := hcard v hv
      have := (hmem v hv).2
      omega) hdem3 (by
      intro v hv w hw hvw
      have h := hbudget v (hmem v hv).1 (hmem v hv).2
      have hv0 := (hmem v hv).2
      have hw0 := (hmem w hw).2
      have h1 : count w ≤ weightedOut D vertices count v := by
        unfold weightedOut
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨(hmem w hw).1, hvw⟩)
      have hcv : count v = 1 := by omega
      have hbv : base v = 0 := by omega
      have hcw : count w = 1 := by omega
      have hvz : v ∉ zeros := fun hm => by have := hz v hm; omega
      constructor
      · show (if base v = 0 then count v + (if v ∈ zeros then 1 else 0) else 2) = 1
        rw [if_pos hbv, if_neg hvz, hcv]
      · show (if base w = 0 then count w + (if w ∈ zeros then 1 else 0) else 2) ≤ 2
        split_ifs <;> omega)
  refine ⟨col, hd, fun v hv => ?_⟩
  have h := hbudget v (hmem v hv).1 (hmem v hv).2
  have hv0 := (hmem v hv).2
  rw [hc v hv]
  unfold packingWeight
  show _ ≤ (if base v = 0 then count v + (if v ∈ zeros then 1 else 0) else 2) * (if base v = 0 then 2 else 1)
  by_cases hb : base v = 0
  · rw [if_pos hb, if_pos hb]; omega
  · rw [if_neg hb, if_neg hb]
    have hvz : v ∉ zeros := fun hm => by have := hz v hm; omega
    rw [if_neg hvz]; omega

theorem wpb {V : Type} [DecidableEq V] (D : V → V → Prop) (vertices zeros : Finset V)
    (count base : V → ℕ) (hirr : ∀ v, ¬D v v)
    (hbudget : ∀ v ∈ vertices, 0 < count v →
      count v + 2 * (base v + weightedOut D vertices count v) ≤ 3)
    (hzsub : zeros ⊆ Support vertices count) (hzsmall : ∀ v ∈ zeros, count v ≤ 2)
    (hz : ∀ v ∈ zeros, base v + weightedOut D vertices count v = 0)
    (alpha : ℕ)
    (hcap : ∀ s ⊆ vertices, (∀ v ∈ s, ∀ w ∈ s, ¬D v w) →
      (∑ v ∈ s, packingWeight base v) ≤ alpha) :
    2 * ((∑ v ∈ vertices, count v) + zeros.card) ≤ 3 * alpha := by
  classical
  obtain ⟨col, hd, hc⟩ := epc D vertices zeros count base hirr hbudget hzsmall hz
  set S := Support vertices count with hS
  have hsum : ∑ v ∈ S, 2 * (count v + if v ∈ zeros then 1 else 0) = 2 * ((∑ v ∈ vertices, count v) + zeros.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [hS]; unfold Support
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> omega)
    · rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hzsub]
  rw [← hsum]
  refine le_trans (Finset.sum_le_sum hc) ?_
  have h2 : ∑ v ∈ S, (col v).card * packingWeight base v = ∑ c : Fin 3, ∑ v ∈ S.filter (fun v => c ∈ col v), packingWeight base v := by
    have : ∀ v, (col v).card * packingWeight base v = ∑ c : Fin 3, if c ∈ col v then packingWeight base v else 0 := by
      intro v
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, smul_eq_mul]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
  rw [h2]
  have : ∑ c : Fin 3, ∑ v ∈ S.filter (fun v => c ∈ col v), packingWeight base v ≤ ∑ c : Fin 3, alpha := by
    apply Finset.sum_le_sum
    intro c _
    refine hcap _ ?_ ?_
    · intro v hv
      have := (Finset.mem_filter.1 hv).1
      rw [hS] at this
      exact (Finset.mem_filter.1 this).1
    · intro v hv w hw h
      rw [Finset.mem_filter] at hv hw
      exact Finset.disjoint_left.1 (hd v hv.1 w hw.1 h) hv.2 hw.2
  simpa using this

theorem rwb {V : Type} [DecidableEq V] (D : V → V → Prop) (vertices fixed zeros : Finset V)
    (count base : V → ℕ) (hirr : ∀ v, ¬D v v) (hf : fixed ⊆ vertices)
    (hbudget : ∀ v ∈ vertices, 0 < count v →
      count v + 2 * (base v + weightedOut D vertices count v) ≤ 3)
    (hzsub : zeros ⊆ Support vertices count) (hzsmall : ∀ v ∈ zeros, count v ≤ 2)
    (hz : ∀ v ∈ zeros, base v + weightedOut D vertices count v = 0)
    (alpha : ℕ)
    (hcap : ∀ s ⊆ liveCandidates D vertices fixed count base,
      (∀ v ∈ s, ∀ w ∈ s, ¬D v w) →
      (∑ v ∈ s, packingWeight (fixedBase D fixed count base) v) ≤ alpha) :
    (∑ v ∈ vertices, count v) + zeros.card ≤
      (∑ v ∈ fixed, count v) + (fixedZeros D fixed count base).card + (3 * alpha) / 2 := by
  classical
  set live := liveCandidates D vertices fixed count base with hlive
  have hlsub : live ⊆ vertices \ fixed := by
    rw [hlive]; exact Finset.filter_subset _ _
  have hsplit : ∀ (A : Finset V), A ⊆ vertices \ fixed → ∀ v,
      weightedOut D fixed count v + weightedOut D A count v ≤ weightedOut D vertices count v := by
    intro A hA v
    unfold weightedOut
    rw [← Finset.sum_union]
    · apply Finset.sum_le_sum_of_subset
      intro w hw
      rcases Finset.mem_union.1 hw with h | h
      · rw [Finset.mem_filter] at h ⊢; exact ⟨hf h.1, h.2⟩
      · rw [Finset.mem_filter] at h ⊢; exact ⟨(Finset.mem_sdiff.1 (hA h.1)).1, h.2⟩
    · apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_sdiff.1 (hA hb)).2 ha
  have hin : ∀ v ∈ vertices \ fixed, 0 < count v → v ∈ live := by
    intro v hv h0
    have hvv := (Finset.mem_sdiff.1 hv).1
    have hb := hbudget v hvv h0
    have h1 := hsplit ∅ (Finset.empty_subset _) v
    rw [hlive]
    unfold liveCandidates
    refine Finset.mem_filter.2 ⟨hv, ?_, ?_⟩
    · unfold fixedBase; omega
    · intro w hw hw0 hwv
      have hbw := hbudget w (hf hw) hw0
      have h2 := hsplit {v} (Finset.singleton_subset_iff.2 hv) w
      have h3 : weightedOut D {v} count w = count v := by
        unfold weightedOut
        rw [Finset.filter_singleton, if_pos hwv, Finset.sum_singleton]
      unfold fixedBase; omega
  have hzlive : zeros \ fixed ⊆ Support live count := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have h1 := hzsub hv.1
    unfold Support at h1 ⊢
    rw [Finset.mem_filter] at h1 ⊢
    exact ⟨hin v (Finset.mem_sdiff.2 ⟨h1.1, hv.2⟩) h1.2, h1.2⟩
  have hw := wpb D live (zeros \ fixed) count (fixedBase D fixed count base) hirr (by
      intro v hv h0
      have hvv := (Finset.mem_sdiff.1 (hlsub hv)).1
      have hb := hbudget v hvv h0
      have h1 := hsplit live hlsub v
      unfold fixedBase; omega) hzlive (fun v hv => hzsmall v (Finset.mem_sdiff.1 hv).1) (by
      intro v hv
      have h0 := hz v (Finset.mem_sdiff.1 hv).1
      have h1 := hsplit live hlsub v
      unfold fixedBase; omega) alpha hcap
  have hsum : ∑ v ∈ vertices, count v = ∑ v ∈ fixed, count v + ∑ v ∈ live, count v := by
    rw [← Finset.sum_sdiff hf, add_comm]
    congr 1
    refine (Finset.sum_subset hlsub (fun v hv hn => ?_)).symm
    by_contra h0
    exact hn (hin v hv (Nat.pos_of_ne_zero h0))
  have hzc : zeros.card ≤ (fixedZeros D fixed count base).card + (zeros \ fixed).card := by
    refine le_trans (Finset.card_le_card (t := fixedZeros D fixed count base ∪ (zeros \ fixed)) ?_) (Finset.card_union_le _ _)
    intro v hv
    rw [Finset.mem_union]
    by_cases h : v ∈ fixed
    · left
      unfold fixedZeros
      have h1 := hzsub hv
      unfold Support at h1
      rw [Finset.mem_filter] at h1
      refine Finset.mem_filter.2 ⟨h, h1.2, hzsmall v hv, ?_⟩
      have h0 := hz v hv
      have h2 := hsplit ∅ (Finset.empty_subset _) v
      unfold fixedBase; omega
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hv, h⟩)
  omega

theorem _root_.solution (D : V → V → Prop) (vertices fixed zeros : Finset V)
    (count base : V → ℕ) (hirr : ∀ v, ¬D v v) (hf : fixed ⊆ vertices)
    (hbudget : ∀ v ∈ vertices, 0 < count v →
      count v + 2 * (base v + weightedOut D vertices count v) ≤ 3)
    (hzsub : zeros ⊆ Support vertices count) (hzsmall : ∀ v ∈ zeros, count v ≤ 2)
    (hz : ∀ v ∈ zeros, base v + weightedOut D vertices count v = 0)
    (alpha : ℕ)
    (hcap : ∀ s ⊆ liveCandidates D vertices fixed count base,
      (∀ v ∈ s, ∀ w ∈ s, ¬D v w) →
      (∑ v ∈ s, packingWeight (fixedBase D fixed count base) v) ≤ alpha) :
    (∑ v ∈ vertices, count v) + zeros.card ≤
      (∑ v ∈ fixed, count v) + (fixedZeros D fixed count base).card + (3 * alpha) / 2  := by
  exact rwb D vertices fixed zeros count base hirr hf hbudget hzsub hzsmall hz alpha hcap


