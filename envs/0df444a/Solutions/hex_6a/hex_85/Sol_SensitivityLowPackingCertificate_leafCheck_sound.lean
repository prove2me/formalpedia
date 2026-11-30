-- Prove2me | solution 1 for SensitivityLowPackingCertificate.leafCheck_sound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:21:25.776628+00:00
-- url     : https://prove2.me/submissions/7f61cac7-36f5-4fd7-bc47-137b0c238b15

import Definitions.hex_c2.hex_30.Def_Sensitivity214439_PairedSemantic_Solutions_CliqueCertificate
import Definitions.hex_dd.hex_93.Def_Sensitivity214439_PairedSemantic_Solutions_LowPackingCertificate
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

namespace SensitivityCliqueCertificate
end SensitivityCliqueCertificate
namespace SensitivityLowPacking
end SensitivityLowPacking
namespace SensitivityLowPackingCertificate
end SensitivityLowPackingCertificate


/-! A finite certificate for the low-one packing problem.  Branches assign an
actual macro multiplicity in {0,1,2,3}; leaves prove weighted independence and
zero-population bounds on the remaining possible macros. -/
open SensitivityLowPackingCertificate
open scoped BigOperators
open SensitivityLowPacking SensitivityCliqueCertificate
set_option autoImplicit false
open scoped Classical


section
open scoped Classical BigOperators
variable {V : Type} [DecidableEq V]
noncomputable def packingWeight (base : V → ℕ) (v : V) : ℕ := if base v = 0 then 2 else 1











noncomputable def fixedBase (D : V → V → Prop) (fixed : Finset V) (count base : V → ℕ) (v : V) : ℕ :=
  base v + weightedOut D fixed count v

noncomputable def fixedZeros (D : V → V → Prop) (fixed : Finset V) (count base : V → ℕ) : Finset V :=
  fixed.filter fun v => 0 < count v ∧ count v ≤ 2 ∧ fixedBase D fixed count base v = 0

noncomputable def liveCandidates (D : V → V → Prop) (vertices fixed : Finset V) (count base : V → ℕ) : Finset V :=
  (vertices \ fixed).filter fun v => fixedBase D fixed count base v ≤ 1 ∧
    ∀ w ∈ fixed, 0 < count w → D w v → count w + 2 * (fixedBase D fixed count base w + 1) ≤ 3



















end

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

theorem wcolor (adj weight : ℕ → ℕ) (classes : List (List ℕ))
    (hgood : ∀ group ∈ classes, SensitivityCliqueCertificate.independentCheck adj group = true)
    (vertices : Finset ℕ) (hclique : Clique adj vertices)
    (hcover : ∀ v ∈ vertices, v ∈ classes.flatten) :
    ∑ v ∈ vertices, weight v ≤ (classes.map (SensitivityWeightedCliqueCertificate.classFee weight)).sum := by
  induction classes generalizing vertices with
  | nil =>
    have hempty : vertices = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      simpa using hcover v hv
    simp [hempty]
  | cons group rest ih =>
    have hfee : ∀ (l : List ℕ) (v : ℕ), v ∈ l → weight v ≤ SensitivityWeightedCliqueCertificate.classFee weight l := by
      intro l v hv
      induction l with
      | nil => simp at hv
      | cons a l ih2 =>
        unfold SensitivityWeightedCliqueCertificate.classFee
        rcases List.mem_cons.1 hv with h | h
        · rw [h]; exact le_max_left _ _
        · exact le_trans (ih2 h) (le_max_right _ _)
    have hinside : ∑ v ∈ vertices.filter (fun v => v ∈ group), weight v ≤ SensitivityWeightedCliqueCertificate.classFee weight group := by
      have h1 : (vertices.filter (fun v => v ∈ group)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro v hv w hw
        have hvm := Finset.mem_filter.mp hv
        have hwm := Finset.mem_filter.mp hw
        by_contra hne
        have hfalse := SensitivityCliqueCertificate.independentCheck_sound (hgood group (List.mem_cons_self)) hvm.2 hwm.2
        have htrue := hclique v hvm.1 w hwm.1 hne
        rw [hfalse] at htrue
        contradiction
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · rw [Finset.card_eq_zero.1 h]; simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
        have : a ∈ vertices.filter (fun v => v ∈ group) := by rw [ha]; simp
        rw [ha, Finset.sum_singleton]
        exact hfee _ _ (Finset.mem_filter.1 this).2
    have houtside := ih (fun next hnext => hgood next (List.mem_cons_of_mem _ hnext))
      (vertices.filter (fun v => v ∉ group))
      (fun v hv w hw hne => hclique v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne)
      (fun v hv => by
        have hvm := Finset.mem_filter.mp hv
        have hmem := hcover v hvm.1
        simp only [List.flatten_cons, List.mem_append] at hmem
        exact hmem.resolve_left hvm.2)
    have hs := Finset.sum_filter_add_sum_filter_not vertices (fun v => v ∈ group) weight
    simp only [List.map_cons, List.sum_cons]
    omega

theorem wsound (adj weight : ℕ → ℕ) (certificate : SensitivityCliqueCertificate.Certificate)
    (mask bound : ℕ) (hcheck : SensitivityWeightedCliqueCertificate.check adj weight mask bound certificate = true)
    (vertices : Finset ℕ) (hmask : InMask mask vertices) (hclique : Clique adj vertices) :
    ∑ v ∈ vertices, weight v ≤ bound := by
  induction certificate generalizing mask bound vertices with
  | color classes =>
    simp only [SensitivityWeightedCliqueCertificate.check] at hcheck
    unfold SensitivityWeightedCliqueCertificate.coloringCheck at hcheck
    obtain ⟨hsize, hrest⟩ := Bool.and_eq_true_iff.mp hcheck
    obtain ⟨hcover, hclasses⟩ := Bool.and_eq_true_iff.mp hrest
    have hsize' := of_decide_eq_true hsize
    have hcover' : mask &&& SensitivityCliqueCertificate.maskOf classes.flatten = mask := of_decide_eq_true hcover
    refine le_trans (wcolor adj weight classes (List.all_eq_true.mp hclasses) vertices hclique ?_) hsize'
    intro v hv
    apply (SensitivityCliqueCertificate.testBit_maskOf classes.flatten v).mp
    have hbit := congrArg (fun n => n.testBit v) hcover'
    simpa only [Nat.testBit_and, hmask v hv, Bool.true_and] using hbit
  | split v inside outside ihin ihout =>
    simp only [SensitivityWeightedCliqueCertificate.check] at hcheck
    obtain ⟨hw, hrest⟩ := Bool.and_eq_true_iff.mp hcheck
    obtain ⟨hin, hout⟩ := Bool.and_eq_true_iff.mp hrest
    have hw' : weight v ≤ bound := of_decide_eq_true hw
    by_cases hv : v ∈ vertices
    · have herase : ∑ w ∈ vertices.erase v, weight w ≤ bound - weight v := by
        apply ihin (mask &&& adj v) (bound - weight v) hin
        · intro w hw
          have hwm := Finset.mem_erase.mp hw
          simp only [Nat.testBit_and, hmask w hwm.2, Bool.true_and]
          exact hclique v hv w hwm.2 (Ne.symm hwm.1)
        · intro a ha b hb hne
          exact hclique a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hne
      have := Finset.sum_erase_add vertices weight hv
      omega
    · apply ihout (mask ^^^ 2 ^ v) bound hout vertices ?_ hclique
      intro w hw
      have hne : v ≠ w := by intro heq; exact hv (heq ▸ hw)
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hne,
        hmask w hw, Bool.bne_false]

theorem _root_.solution (g : Graph) (hg : graphCheck g = true) (state : State)
    (count : ℕ → ℕ) (zeros : Finset ℕ) (hf : state.fixed ⊆ g.vertices.toFinset)
    (ha : Agrees state count) (hfit : Fits g count zeros)
    (total zero alpha zeroAlpha : ℕ) (weightCert zeroCert : Certificate)
    (hc : leafCheck g state total zero alpha zeroAlpha weightCert zeroCert = true) :
    (∑ v ∈ g.vertices.toFinset, count v) + zeros.card ≤ total ∧ zeros.card ≤ zero  := by
  classical
  unfold leafCheck at hc
  obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h2, hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hrest
  have h1' := of_decide_eq_true h1
  have h2' := of_decide_eq_true h2
  have hirr : ∀ v, ¬ directed g v v := fun v h => h.1 rfl
  have hfb : fixedBase (directed g) state.fixed count g.base = rawBase g state := by
    funext v
    unfold fixedBase rawBase weightedOut
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [ha w hw]
    split_ifs <;> rfl
  have hfz : fixedZeros (directed g) state.fixed count g.base = rawFixedZeros g state := by
    unfold fixedZeros rawFixedZeros
    rw [hfb]
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hv => by rw [ha v hv])
  have hmass : rawMass state = ∑ v ∈ state.fixed, count v := Finset.sum_congr rfl (fun v hv => ha v hv)
  have hlive : liveCandidates (directed g) g.vertices.toFinset state.fixed count g.base = rawLive g state := by
    unfold liveCandidates rawLive
    rw [hfb]
    ext v
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
    refine forall₂_congr (fun w hw => ?_)
    rw [ha w hw]
  have hcompat : ∀ s : Finset ℕ, s ⊆ g.vertices.toFinset → (∀ v ∈ s, ∀ w ∈ s, ¬ directed g v w) → Clique g.compatible s := by
    intro s hs hind v hv w hw hne
    unfold graphCheck at hg
    have hv' : v ∈ g.vertices := List.mem_toFinset.1 (hs hv)
    have hw' : w ∈ g.vertices := List.mem_toFinset.1 (hs hw)
    have := List.all_eq_true.1 (List.all_eq_true.1 hg v hv') w hw'
    exact of_decide_eq_true this hne (hind v hv w hw) (hind w hw v hv)
  have hlsub : rawLive g state ⊆ g.vertices.toFinset := by
    unfold rawLive
    exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have main := rwb (directed g) g.vertices.toFinset state.fixed zeros count g.base hirr hf hfit.budget hfit.zeroSupport
    hfit.zeroSmall hfit.zeroLoad alpha (by
      intro s hs hind
      rw [hlive] at hs
      rw [hfb]
      have hw : ∑ v ∈ s, rawWeight g state v ≤ alpha := by
        refine wsound g.compatible (rawWeight g state) weightCert (liveMask g state) alpha h3 s ?_ (hcompat s (hs.trans hlsub) hind)
        intro v hv
        unfold liveMask
        rw [SensitivityCliqueCertificate.testBit_maskOf, List.mem_filter, decide_eq_true_eq]
        exact ⟨List.mem_toFinset.1 (hlsub (hs hv)), hs hv⟩
      exact hw)
  rw [hfz, ← hmass] at main
  refine ⟨by omega, ?_⟩
  have hzf : (zeros \ state.fixed).card ≤ zeroAlpha := by
    have hsub : zeros \ state.fixed ⊆ (rawLive g state).filter (fun w => rawBase g state w = 0) := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      have hs := hfit.zeroSupport hv.1
      unfold Support at hs
      rw [Finset.mem_filter] at hs
      have h0 := hfit.zeroLoad v hv.1
      have hsp : weightedOut (directed g) state.fixed count v ≤ weightedOut (directed g) g.vertices.toFinset count v := by
        unfold weightedOut
        refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hf hu.1, hu.2⟩
      have hb0 : rawBase g state v = 0 := by
        rw [← hfb]; unfold fixedBase; omega
      refine Finset.mem_filter.2 ⟨?_, hb0⟩
      unfold rawLive
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hs.1, hv.2⟩, by omega, fun w hw hw0 hwv => ?_⟩
      have hbw := hfit.budget w (hf hw) (by rw [← ha w hw]; exact hw0)
      have h3' : weightedOut (directed g) state.fixed count w + count v ≤ weightedOut (directed g) g.vertices.toFinset count w := by
        unfold weightedOut
        rw [add_comm, ← Finset.sum_insert (f := count) (a := v)]
        · apply Finset.sum_le_sum_of_subset
          intro u hu
          rcases Finset.mem_insert.1 hu with h | h
          · rw [h]; simp only [Finset.mem_filter]; exact ⟨hs.1, hwv⟩
          · simp only [Finset.mem_filter] at h ⊢; exact ⟨hf h.1, h.2⟩
        · intro h; simp only [Finset.mem_filter] at h; exact hv.2 h.1
      have : fixedBase (directed g) state.fixed count g.base w = rawBase g state w := congrFun hfb w
      unfold fixedBase at this
      rw [ha w hw]
      have := hs.2
      omega
    have hind : ∀ v ∈ zeros \ state.fixed, ∀ w ∈ zeros \ state.fixed, ¬ directed g v w := by
      intro v hv w hw h
      have h0 := hfit.zeroLoad v (Finset.mem_sdiff.1 hv).1
      have hs := hfit.zeroSupport (Finset.mem_sdiff.1 hw).1
      unfold Support at hs
      rw [Finset.mem_filter] at hs
      have : count w ≤ weightedOut (directed g) g.vertices.toFinset count v := by
        unfold weightedOut
        refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
        simp only [Finset.mem_filter]; exact ⟨hs.1, h⟩
      omega
    have hsv : zeros \ state.fixed ⊆ g.vertices.toFinset := (hsub.trans (Finset.filter_subset _ _)).trans hlsub
    refine SensitivityCliqueCertificate.check_sound g.compatible zeroCert (zeroMask g state) zeroAlpha h4 _ ?_ (hcompat _ hsv hind)
    intro v hv
    unfold zeroMask
    rw [SensitivityCliqueCertificate.testBit_maskOf, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_toFinset.1 (hsv hv), hsub hv⟩
  have hzc : zeros.card ≤ (rawFixedZeros g state).card + (zeros \ state.fixed).card := by
    refine le_trans (Finset.card_le_card (t := rawFixedZeros g state ∪ (zeros \ state.fixed)) ?_) (Finset.card_union_le _ _)
    intro v hv
    rw [Finset.mem_union]
    by_cases h : v ∈ state.fixed
    · left
      rw [← hfz]
      unfold fixedZeros
      have hs := hfit.zeroSupport hv
      unfold Support at hs
      rw [Finset.mem_filter] at hs
      refine Finset.mem_filter.2 ⟨h, hs.2, hfit.zeroSmall v hv, ?_⟩
      have h0 := hfit.zeroLoad v hv
      have hsp : weightedOut (directed g) state.fixed count v ≤ weightedOut (directed g) g.vertices.toFinset count v := by
        unfold weightedOut
        refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hf hu.1, hu.2⟩
      unfold fixedBase; omega
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hv, h⟩)
  omega


