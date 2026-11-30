-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:54.813442+00:00
-- url     : https://prove2.me/submissions/35d5040f-1199-4059-b078-1c1f5c5653a5

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments
set_option autoImplicit false
namespace SignFreeOracle.Separation.LocalExpl
open QAlgorithms.Complexity SignFreeOracle.Separation DynOracleConn
theorem transcript_spec {Q Ans R : Type} (t : ProbeTree Q Ans R) (O : Q → Ans) :
    ∀ e ∈ t.transcript O, e.2 = O e.1 := by
  induction t with
  | done r => simp [ProbeTree.transcript]
  | probe q k ih =>
    intro e he
    simp only [ProbeTree.transcript, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he
theorem transcript_agree {Q Ans R : Type} (t : ProbeTree Q Ans R) (O O' : Q → Ans) (k : ℕ)
    (h : ∀ e ∈ (t.transcript O).take k, O' e.1 = e.2) :
    (t.transcript O').take k = (t.transcript O).take k ∧
    ((t.transcript O')[k]?).map Prod.fst = ((t.transcript O)[k]?).map Prod.fst := by
  induction t generalizing k with
  | done r => simp [ProbeTree.transcript]
  | probe q kk ih =>
    cases k with
    | zero => simp [ProbeTree.transcript]
    | succ k =>
      simp only [ProbeTree.transcript, List.take_succ_cons, List.mem_cons, forall_eq_or_imp] at h
      obtain ⟨h1, h2⟩ := h
      simp only [ProbeTree.transcript, h1, List.take_succ_cons, List.getElem?_cons_succ]
      have := ih (O q) k h2
      exact ⟨by rw [this.1], this.2⟩
theorem agq_cases {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N)) (q : Fin N × ℕ) :
    anyGraphQuery G π q = q.1 ∨ G.Adj (π.symm q.1) (π.symm (anyGraphQuery G π q)) := by
  classical
  unfold anyGraphQuery
  generalize hl : (Finset.univ.filter fun y => G.Adj (π.symm q.1) (π.symm y)).sort (· ≤ ·) = l
  rcases lt_or_ge q.2 l.length with h | h
  · right
    rw [List.getD_eq_getElem _ _ h]
    have hm : l[q.2] ∈ l := List.getElem_mem h
    generalize l[q.2] = y at hm ⊢
    rw [← hl, Finset.mem_sort] at hm
    simpa using hm
  · left; rw [List.getD_eq_default _ _ h]
theorem rooted_of_not_fresh {N : ℕ} (G Y : SimpleGraph (Fin N)) (hGY : G ≤ Y)
    (π : Equiv.Perm (Fin N)) (seed : Set (Fin N)) (H : List ((Fin N × ℕ) × Fin N))
    (hH : ∀ e ∈ H, e.2 = anyGraphQuery G π e.1)
    (hF : ¬ FreshNonisolated Y π seed H) : RootedAddresses G π seed H := by
  intro k
  simp only
  set S : Set (Fin N) := seed ∪ {x | ∃ e ∈ H.take k, e.1.1 = x} with hS
  have key : ∀ j, j < k → ∀ e, H[j]? = some e → e.1.1 ∈ S →
      (¬ ∃ u, G.Adj (π.symm e.1.1) u) ∨ ∃ u, ∃ hu : u ∈ S, ∃ hv : e.1.1 ∈ S, u ∈ seed ∧
        ((G.map π.toEmbedding).induce S).Reachable ⟨u, hu⟩ ⟨e.1.1, hv⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hjk e he hxS
    by_cases hseed : e.1.1 ∈ seed
    · exact Or.inr ⟨e.1.1, hxS, hxS, hseed, SimpleGraph.Reachable.refl _⟩
    by_cases hfresh : ∀ old ∈ H.take j, e.1.1 ≠ old.2
    · left
      intro ⟨u, hu⟩
      exact hF ⟨j, e, he, hseed, hfresh, u, hGY hu⟩
    · push Not at hfresh
      obtain ⟨old, hold, hxe⟩ := hfresh
      obtain ⟨j', hj', hold'⟩ := List.getElem_of_mem hold
      have hjb : j' < j ∧ j' < H.length := by
        have := hj'; rw [List.length_take] at this; omega
      rw [List.getElem_take] at hold'
      have hj'j : j' < j := hjb.1
      have hold2 : H[j']? = some old := by
        rw [List.getElem?_eq_getElem hjb.2]
        exact congrArg some hold'
      have holdmem : old ∈ H := List.mem_of_getElem? hold2
      have hrep := hH old holdmem
      have holdS : old.1.1 ∈ S := Or.inr ⟨old, List.mem_take_iff_getElem.mpr
          ⟨j', by omega, by simpa using hold'⟩, rfl⟩
      have ih' := ih j' hj'j (by omega) old hold2 holdS
      rcases agq_cases G π old.1 with hq | hq
      ·
        have hx : e.1.1 = old.1.1 := by rw [hxe, hrep, hq]
        rw [hx]; exact ih'
      · have hadj : G.Adj (π.symm old.1.1) (π.symm e.1.1) := by rw [hxe, hrep]; exact hq
        right
        rcases ih' with hiso | ⟨u, hu, hv, hus, hr⟩
        · exact absurd ⟨_, hadj⟩ hiso
        refine ⟨u, hu, hxS, hus, hr.trans ?_⟩
        apply SimpleGraph.Adj.reachable
        show (G.map π.toEmbedding).Adj old.1.1 e.1.1
        rw [SimpleGraph.map_adj]
        exact ⟨π.symm old.1.1, π.symm e.1.1, hadj, by simp, by simp⟩
  intro v hv
  rcases hv with hv | ⟨e, he, rfl⟩
  · exact Or.inr ⟨v, Or.inl hv, Or.inl hv, hv, SimpleGraph.Reachable.refl _⟩
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hj
    rw [List.getElem_take] at hje
    exact key j (by omega) e (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hje)
      (Or.inr ⟨e, he, rfl⟩)
theorem sort_getD_spec {N : ℕ} (s : Finset (Fin N)) (i : ℕ) (x : Fin N) (hi : i < s.card) :
    (s.sort (· ≤ ·)).getD i x ∈ s ∧
      (s.filter (· < (s.sort (· ≤ ·)).getD i x)).card = i := by
  have hl : i < (s.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hi
  rw [List.getD_eq_getElem _ _ hl]
  have hf : (s.sort (· ≤ ·))[i] = s.orderEmbOfFin rfl ⟨i, hi⟩ := by
    rw [Finset.orderEmbOfFin_apply]; rfl
  rw [hf]
  refine ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
  have : s.filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩) =
      (Finset.univ.filter (fun j : Fin s.card => j < ⟨i, hi⟩)).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hlt⟩
      have : z ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (s.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_map]
  have : (Finset.univ.filter (fun j : Fin s.card => j < ⟨i, hi⟩)) = Finset.Iio ⟨i, hi⟩ := by
    ext j; simp
  rw [this, Fin.card_Iio]
theorem sort_getD_char {N : ℕ} (s : Finset (Fin N)) (i : ℕ) (x y : Fin N) (hy : y ∈ s)
    (hc : (s.filter (· < y)).card = i) : (s.sort (· ≤ ·)).getD i x = y := by
  have : y ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨j, rfl⟩ := this
  have hspec := sort_getD_spec s j.val x j.isLt
  have hf : (s.sort (· ≤ ·)).getD j.val x = s.orderEmbOfFin rfl j := by
    rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact j.isLt),
      Finset.orderEmbOfFin_apply]; rfl
  rw [hf] at hspec
  have : j.val = i := by rw [← hc, hspec.2]
  rw [← this, hf]
theorem sort_getD_out {N : ℕ} (s : Finset (Fin N)) (i : ℕ) (x : Fin N) (hi : s.card ≤ i) :
    (s.sort (· ≤ ·)).getD i x = x :=
  List.getD_eq_default _ _ (by rw [Finset.length_sort]; exact hi)
theorem agq_eq {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N)) (q : Fin N × ℕ)
    [DecidablePred fun y => G.Adj (π.symm q.1) (π.symm y)] :
    anyGraphQuery G π q =
      ((Finset.univ.filter fun y => G.Adj (π.symm q.1) (π.symm y)).sort (· ≤ ·)).getD q.2 q.1 := by
  unfold anyGraphQuery
  congr 2
  exact Finset.filter_congr_decidable _ _ _
theorem agq_swap {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N)) (c d : Fin N)
    (q : Fin N × ℕ) (hxc : q.1 ≠ c) (hxd : q.1 ≠ d)
    (hgen : anyGraphQuery G π q ≠ q.1 → anyGraphQuery G π q ≠ c ∧ anyGraphQuery G π q ≠ d ∧
      (d < anyGraphQuery G π q ↔ c < anyGraphQuery G π q)) :
    anyGraphQuery G (Equiv.swap c d * π) q = anyGraphQuery G π q := by
  classical
  rw [agq_eq G π q] at hgen ⊢
  rw [agq_eq G (Equiv.swap c d * π) q]
  set S := Finset.univ.filter fun y => G.Adj (π.symm q.1) (π.symm y) with hS
  have hS' : (Finset.univ.filter fun y => G.Adj ((Equiv.swap c d * π).symm q.1)
      ((Equiv.swap c d * π).symm y)) = S.map (Equiv.swap c d).toEmbedding := by
    ext z
    rw [Finset.mem_map_equiv, hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxc hxd]
  rw [hS']
  rcases lt_or_ge q.2 S.card with hi | hi
  · obtain ⟨hmem, hcnt⟩ := sort_getD_spec S q.2 q.1 hi
    set y := (S.sort (· ≤ ·)).getD q.2 q.1 with hy
    have hyx : y ≠ q.1 := by
      intro h
      have := hmem
      rw [hS, Finset.mem_filter, h] at this
      exact G.loopless.irrefl _ this.2
    obtain ⟨hyc, hyd, hside⟩ := hgen hyx
    apply sort_getD_char
    · rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hyc hyd]
      exact hmem
    · rw [← hcnt, Finset.filter_map, Finset.card_map]
      congr 1
      apply Finset.filter_congr
      intro z _
      simp only [Function.comp_apply, Equiv.coe_toEmbedding]
      rcases eq_or_ne z c with rfl | hzc
      · rw [Equiv.swap_apply_left]; exact hside
      rcases eq_or_ne z d with rfl | hzd
      · rw [Equiv.swap_apply_right]; exact hside.symm
      rw [Equiv.swap_apply_of_ne_of_ne hzc hzd]
  · rw [sort_getD_out _ _ _ (by rw [Finset.card_map]; exact hi), sort_getD_out _ _ _ hi]
section Counting
open scoped Classical
variable {N : ℕ} (σ : PartialLabel N)
noncomputable def Ext : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter (Extends σ)
noncomputable def freeL : Finset (Fin N) := Finset.univ \ fixedSeed σ
noncomputable def btw (x y : Fin N) : ℕ :=
  ((freeL σ).filter (fun z => min x y < z ∧ z < max x y)).card
noncomputable def nonIso (Y : SimpleGraph (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun v => ∃ u, Y.Adj v u)
def NearP (Y : SimpleGraph (Fin N)) (T : ℕ) (π : Equiv.Perm (Fin N)) : Prop :=
  ∃ v w, v ∈ nonIso Y ∧ w ∈ nonIso Y ∧ v ≠ w ∧ π w ∉ fixedSeed σ ∧ btw σ (π v) (π w) < T
theorem mem_fixedSeed_iff (y : Fin N) : y ∈ fixedSeed σ ↔ ∃ v, σ.val v = some y := by
  unfold fixedSeed
  simp
theorem ext_swap {π : Equiv.Perm (Fin N)} (hπ : π ∈ Ext σ) {c d : Fin N}
    (hc : c ∉ fixedSeed σ) (hd : d ∉ fixedSeed σ) : Equiv.swap c d * π ∈ Ext σ := by
  unfold Ext at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  intro v y hv
  have hy : y ∈ fixedSeed σ := (mem_fixedSeed_iff σ y).mpr ⟨v, hv⟩
  rw [Equiv.Perm.mul_apply, hπ v y hv]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hc (h ▸ hy)) (fun h => hd (h ▸ hy))
theorem card_close_above (p : Fin N) (T : ℕ) :
    ((freeL σ).filter (fun c => p < c ∧ btw σ p c < T)).card ≤ T := by
  have : ((freeL σ).filter (fun c => p < c ∧ btw σ p c < T)).card ≤ (Finset.range T).card := by
    apply Finset.card_le_card_of_injOn (fun c => btw σ p c)
    · intro c hc
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_range, Set.mem_Iio]; exact hc.2.2
    · intro c1 hc1 c2 hc2 heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc1 hc2
      by_contra hne
      have key : ∀ a b : Fin N, a ∈ freeL σ → p < a → a < b → btw σ p a < btw σ p b := by
        intro a b ha hpa hab
        unfold btw
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            refine ⟨ha, ?_, ?_⟩
            · rw [min_eq_left (le_of_lt (lt_trans hpa hab))]; exact hpa
            · rw [max_eq_right (le_of_lt (lt_trans hpa hab))]; exact hab
          · simp only [Finset.mem_filter, not_and]
            intro _ _
            rw [max_eq_right (le_of_lt hpa)]; exact lt_irrefl a
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          rw [min_eq_left (le_of_lt hpa), max_eq_right (le_of_lt hpa)] at hz
          rw [min_eq_left (le_of_lt (lt_trans hpa hab)), max_eq_right (le_of_lt (lt_trans hpa hab))]
          exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hab⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd heq (ne_of_lt (key c1 c2 hc1.1 hc1.2.1 h))
      · exact absurd heq (ne_of_gt (key c2 c1 hc2.1 hc2.2.1 h))
  simpa using this
theorem btw_comm (x y : Fin N) : btw σ x y = btw σ y x := by
  unfold btw; rw [min_comm, max_comm]
theorem card_close_below (p : Fin N) (T : ℕ) :
    ((freeL σ).filter (fun c => c < p ∧ btw σ p c < T)).card ≤ T := by
  have : ((freeL σ).filter (fun c => c < p ∧ btw σ p c < T)).card ≤ (Finset.range T).card := by
    apply Finset.card_le_card_of_injOn (fun c => btw σ p c)
    · intro c hc
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_range, Set.mem_Iio]; exact hc.2.2
    · intro c1 hc1 c2 hc2 heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc1 hc2
      by_contra hne
      have key : ∀ a b : Fin N, a ∈ freeL σ → a < p → b < a → btw σ p a < btw σ p b := by
        intro a b ha hpa hab
        unfold btw
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            refine ⟨ha, ?_, ?_⟩
            · rw [min_eq_right (le_of_lt (lt_trans hab hpa))]; exact hab
            · rw [max_eq_left (le_of_lt (lt_trans hab hpa))]; exact hpa
          · simp only [Finset.mem_filter, not_and]
            intro _ h
            rw [min_eq_right (le_of_lt hpa)] at h; exact absurd h (lt_irrefl a)
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          rw [min_eq_right (le_of_lt hpa), max_eq_left (le_of_lt hpa)] at hz
          rw [min_eq_right (le_of_lt (lt_trans hab hpa)), max_eq_left (le_of_lt (lt_trans hab hpa))]
          exact ⟨hz.1, lt_trans hab hz.2.1, hz.2.2⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd heq (ne_of_gt (key c2 c1 hc2.1 hc2.2.1 h))
      · exact absurd heq (ne_of_lt (key c1 c2 hc1.1 hc1.2.1 h))
  simpa using this
theorem card_close (p : Fin N) (T : ℕ) :
    ((freeL σ).filter (fun c => c = p ∨ btw σ p c < T)).card ≤ 2 * T + 1 := by
  have hsub : (freeL σ).filter (fun c => c = p ∨ btw σ p c < T) ⊆
      {p} ∪ ((freeL σ).filter (fun c => p < c ∧ btw σ p c < T) ∪
        (freeL σ).filter (fun c => c < p ∧ btw σ p c < T)) := by
    intro c hc
    simp only [Finset.mem_filter] at hc
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    rcases hc.2 with h | h
    · exact Or.inl h
    rcases lt_trichotomy c p with h' | h' | h'
    · exact Or.inr (Or.inr ⟨hc.1, h', h⟩)
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨hc.1, h', h⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 1 + (T + T) := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        exact Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (card_close_above σ p T) (card_close_below σ p T))) 1
    _ = 2 * T + 1 := by ring
theorem near_pair_count (v w : Fin N) (hvw : v ≠ w) (T : ℕ) :
    ((Ext σ).filter (fun π => π w ∉ fixedSeed σ ∧ btw σ (π v) (π w) < T)).card *
      (freeL σ).card ≤ (2 * T + 1) * (Ext σ).card := by
  set A := (Ext σ).filter (fun π => π w ∉ fixedSeed σ ∧ btw σ (π v) (π w) < T)
  set f : Equiv.Perm (Fin N) × Fin N → Equiv.Perm (Fin N) := fun p => Equiv.swap (p.1 w) p.2 * p.1
  have hmaps : ((A ×ˢ freeL σ : Finset _) : Set _).MapsTo f (Ext σ) := by
    intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, Finset.mem_filter] at hp
    exact ext_swap σ hp.1.1 hp.1.2.1 (by have := hp.2; unfold freeL at this; simpa using this)
  rw [← Finset.card_product, Finset.card_eq_sum_card_fiberwise hmaps]
  rw [mul_comm]
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro π hπ
  refine le_trans ?_ (card_close σ (π v) T)
  apply Finset.card_le_card_of_injOn (fun p => p.1 w)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, A, Finset.mem_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨_, hpw, hbt⟩, hd⟩, hfp⟩ := hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨by unfold freeL; simpa using hpw, ?_⟩
    have hdπ : π w = p.2 := by rw [← hfp]; simp [f]
    have hp1 : p.1 = Equiv.swap (p.1 w) p.2 * π := by
      rw [← hfp]; simp only [f, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    by_cases hc : p.1 w = π v
    · exact Or.inl hc
    · right
      have hne : π v ≠ p.2 := by
        rw [← hdπ]; exact fun h => hvw (π.injective h)
      have : p.1 v = π v := by
        rw [hp1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hc) hne]
      rw [← this]; exact hbt
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp1 hp2
    simp only at heq
    have hd1 : π w = p1.2 := by rw [← hp1.2]; simp [f]
    have hd2 : π w = p2.2 := by rw [← hp2.2]; simp [f]
    have e1 : p1.1 = Equiv.swap (p1.1 w) p1.2 * π := by
      rw [← hp1.2]; simp only [f, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have e2 : p2.1 = Equiv.swap (p2.1 w) p2.2 * π := by
      rw [← hp2.2]; simp only [f, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h2 : p1.2 = p2.2 := hd1.symm.trans hd2
    ext1
    · rw [e1, e2, heq, h2]
    · exact h2
end Counting
section Bad
open scoped Classical
variable {N : ℕ} (σ : PartialLabel N) (G Y : SimpleGraph (Fin N))
  (t : ProbeTree (Fin N × ℕ) (Fin N) Bool)
noncomputable def Hs (π : Equiv.Perm (Fin N)) : List ((Fin N × ℕ) × Fin N) := t.transcript (anyGraphQuery G π)
noncomputable def BadKW (T k : ℕ) (w : Fin N) : Finset (Equiv.Perm (Fin N)) :=
  (Ext σ).filter (fun π => ¬ NearP σ Y T π ∧ w ∈ nonIso Y ∧ ∃ e, (Hs G t π)[k]? = some e ∧
    e.1.1 = π w ∧ π w ∉ fixedSeed σ ∧ ∀ old ∈ (Hs G t π).take k, π w ≠ old.2 ∧ π w ≠ old.1.1)
noncomputable def Valid (k : ℕ) (w : Fin N) (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  (freeL σ).filter (fun d => d ≠ π w ∧ ∀ old ∈ (Hs G t π).take k, d ≠ old.1.1 ∧ d ≠ old.2 ∧
     (old.2 ≠ old.1.1 → (d < old.2 ↔ π w < old.2)))
theorem swap_transcript (π : Equiv.Perm (Fin N)) (k : ℕ) (w d : Fin N)
    (hB : ∀ old ∈ (Hs G t π).take k, π w ≠ old.2 ∧ π w ≠ old.1.1)
    (hd : d ∈ Valid σ G t k w π) :
    (Hs G t (Equiv.swap (π w) d * π)).take k = (Hs G t π).take k ∧
    ((Hs G t (Equiv.swap (π w) d * π))[k]?).map Prod.fst = ((Hs G t π)[k]?).map Prod.fst := by
  unfold Hs
  apply transcript_agree
  intro e' he'
  have hrep := transcript_spec t (anyGraphQuery G π) e' (List.mem_of_mem_take he')
  unfold Valid at hd
  simp only [Finset.mem_filter] at hd
  obtain ⟨hd2, hd3, hd4⟩ := hd.2.2 e' he'
  obtain ⟨hb1, hb2⟩ := hB e' he'
  rw [hrep]
  apply agq_swap G π (π w) d e'.1 (Ne.symm hb2) (Ne.symm hd2)
  intro hne
  rw [← hrep] at hne ⊢
  exact ⟨Ne.symm hb1, Ne.symm hd3, hd4 hne⟩
theorem badkw_card (T k : ℕ) (w : Fin N)
    (hval : ∀ π ∈ BadKW σ G Y t T k w, T - k ≤ (Valid σ G t k w π).card) :
    (BadKW σ G Y t T k w).card * (T - k) ≤ (Ext σ).card := by
  have h1 : (BadKW σ G Y t T k w).card * (T - k) ≤
      ((BadKW σ G Y t T k w).sigma (fun π => Valid σ G t k w π)).card := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hval
  refine h1.trans ?_
  apply Finset.card_le_card_of_injOn (fun p => Equiv.swap (p.1 w) p.2 * p.1)
  · intro p hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hp
    have hb := hp.1
    unfold BadKW at hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨_, _, e, _, _, hns, _⟩ := hb.2
    have hv := hp.2
    unfold Valid at hv
    simp only [Finset.mem_filter] at hv
    exact ext_swap σ hb.1 hns (by have := hv.1; unfold freeL at this; simpa using this)
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hp1 hp2
    simp only at heq
    have get : ∀ p : (_ : Equiv.Perm (Fin N)) × Fin N, p.1 ∈ BadKW σ G Y t T k w →
        p.2 ∈ Valid σ G t k w p.1 →
        ((Hs G t (Equiv.swap (p.1 w) p.2 * p.1))[k]?).map (fun e => e.1.1) = some (p.1 w) := by
      intro p hb hv
      unfold BadKW at hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨_, _, e, he, hew, _, hB⟩ := hb.2
      have := (swap_transcript σ G t p.1 k w p.2 hB hv).2
      rw [he] at this
      have h2 : ((Hs G t (Equiv.swap (p.1 w) p.2 * p.1))[k]?).map (fun e => e.1.1) =
          (((Hs G t (Equiv.swap (p.1 w) p.2 * p.1))[k]?).map Prod.fst).map Prod.fst := by
        rw [Option.map_map]; rfl
      rw [h2, this]; simp [hew]
    have g1 := get p1 hp1.1 hp1.2
    have g2 := get p2 hp2.1 hp2.2
    rw [heq] at g1
    have hc : p1.1 w = p2.1 w := by rw [g1] at g2; exact Option.some_injective _ g2
    have hd : p1.2 = p2.2 := by
      have a1 : (Equiv.swap (p1.1 w) p1.2 * p1.1) w = p1.2 := by simp
      have a2 : (Equiv.swap (p2.1 w) p2.2 * p2.1) w = p2.2 := by simp
      rw [← a1, ← a2, heq]
    have hp : p1.1 = p2.1 := by
      have e1 : p1.1 = Equiv.swap (p1.1 w) p1.2 * (Equiv.swap (p1.1 w) p1.2 * p1.1) := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have e2 : p2.1 = Equiv.swap (p2.1 w) p2.2 * (Equiv.swap (p2.1 w) p2.2 * p2.1) := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [e1, e2, heq, hc, hd]
    exact Sigma.ext hp (heq_of_eq hd)
theorem valid_card (hGY : G ≤ Y) (T k : ℕ) (w : Fin N) (hTf : T + 1 ≤ (freeL σ).card)
    (π : Equiv.Perm (Fin N)) (hπ : π ∈ BadKW σ G Y t T k w) :
    T - k ≤ (Valid σ G t k w π).card := by
  unfold BadKW at hπ
  simp only [Finset.mem_filter] at hπ
  obtain ⟨_, hnear, hw, e, he, hew, hns, hB⟩ := hπ
  set R := (Hs G t π).take k with hR
  set c := π w with hc
  set GR : Finset (Fin N) := Finset.univ.filter (fun y => ∃ o ∈ R, o.2 ≠ o.1.1 ∧ o.2 = y) with hGR
  set Addr : Finset (Fin N) := Finset.univ.filter (fun x => ∃ o ∈ R, o.1.1 = x) with hAddr
  set W := (freeL σ).filter (fun z => z ≠ c ∧ ∀ y ∈ GR, ¬ (min z c ≤ y ∧ y ≤ max z c)) with hW
  have hAddrc : Addr.card ≤ k := by
    have : Addr ⊆ (R.map (fun o => o.1.1)).toFinset := by
      intro x hx
      simp only [hAddr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨o, ho, rfl⟩
    refine (Finset.card_le_card this).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map]; exact List.length_take_le _ _
  have hsub : W \ Addr ⊆ Valid σ G t k w π := by
    intro z hz
    simp only [Finset.mem_sdiff, hW, Finset.mem_filter, hAddr, Finset.mem_univ, true_and,
      not_exists, not_and] at hz
    obtain ⟨⟨hzf, hzc, hzGR⟩, hzA⟩ := hz
    unfold Valid
    simp only [Finset.mem_filter]
    refine ⟨hzf, hzc, ?_⟩
    intro old hold
    have hold1 : z ≠ old.1.1 := fun h => hzA old hold h.symm
    refine ⟨hold1, ?_, ?_⟩
    · intro hz2
      by_cases hg : old.2 = old.1.1
      · exact hold1 (hz2.trans hg)
      · have hmem : old.2 ∈ GR := by
          simp only [hGR, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨old, hold, hg, rfl⟩
        exact hzGR old.2 hmem (by rw [← hz2]; exact min_le_left _ _)
          (by rw [← hz2]; exact le_max_left _ _)
    · intro hg
      have hmem : old.2 ∈ GR := by
        simp only [hGR, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨old, hold, hg, rfl⟩
      have hy := hzGR old.2 hmem
      constructor
      · intro hlt
        by_contra hcy
        push Not at hcy
        exact hy ((min_le_left _ _).trans (le_of_lt hlt)) (le_max_of_le_right hcy)
      · intro hlt
        by_contra hzy
        push Not at hzy
        exact hy ((min_le_right _ _).trans (le_of_lt hlt)) (le_max_of_le_left hzy)
  have hfar : ∀ y ∈ GR, T ≤ btw σ y c := by
    intro y hy
    simp only [hGR, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨o, ho, hgo, rfl⟩ := hy
    have hrep := transcript_spec t (anyGraphQuery G π) o (List.mem_of_mem_take ho)
    have hadj : G.Adj (π.symm o.1.1) (π.symm o.2) := by
      rcases agq_cases G π o.1 with h | h
      · exact absurd (hrep.trans h) hgo
      · rw [hrep]; exact h
    by_contra hlt
    push Not at hlt
    apply hnear
    refine ⟨π.symm o.2, w, ?_, hw, ?_, hns, ?_⟩
    · unfold nonIso; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, (hGY hadj).symm⟩
    · intro h
      have : o.2 = π w := by rw [← h]; simp
      exact (hB o ho).1 this.symm
    · simpa using hlt
  have hcGR : c ∉ GR := by
    simp only [hGR, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro o ho _ h
    exact (hB o ho).1 h.symm
  have hWT : T ≤ W.card := by
    by_cases h1 : (GR.filter (· < c)).Nonempty
    · set y0 := (GR.filter (· < c)).max' h1
      have hy0 : y0 ∈ GR.filter (· < c) := Finset.max'_mem _ _
      simp only [Finset.mem_filter] at hy0
      have hb := hfar y0 hy0.1
      unfold btw at hb
      rw [min_eq_left (le_of_lt hy0.2), max_eq_right (le_of_lt hy0.2)] at hb
      refine hb.trans (Finset.card_le_card ?_)
      intro z hz
      simp only [Finset.mem_filter] at hz
      simp only [hW, Finset.mem_filter]
      refine ⟨hz.1, ne_of_lt hz.2.2, ?_⟩
      intro y hy hyy
      rw [min_eq_left (le_of_lt hz.2.2), max_eq_right (le_of_lt hz.2.2)] at hyy
      have hyc : y < c := lt_of_le_of_ne hyy.2 (fun h => hcGR (h ▸ hy))
      have : y ≤ y0 := Finset.le_max' _ y (by simp only [Finset.mem_filter]; exact ⟨hy, hyc⟩)
      exact absurd (lt_of_lt_of_le hz.2.1 hyy.1) (not_lt.mpr this)
    by_cases h2 : (GR.filter (c < ·)).Nonempty
    · set y1 := (GR.filter (c < ·)).min' h2
      have hy1 : y1 ∈ GR.filter (c < ·) := Finset.min'_mem _ _
      simp only [Finset.mem_filter] at hy1
      have hb := hfar y1 hy1.1
      unfold btw at hb
      rw [min_eq_right (le_of_lt hy1.2), max_eq_left (le_of_lt hy1.2)] at hb
      refine hb.trans (Finset.card_le_card ?_)
      intro z hz
      simp only [Finset.mem_filter] at hz
      simp only [hW, Finset.mem_filter]
      refine ⟨hz.1, ne_of_gt hz.2.1, ?_⟩
      intro y hy hyy
      rw [min_eq_right (le_of_lt hz.2.1), max_eq_left (le_of_lt hz.2.1)] at hyy
      have hyc : c < y := lt_of_le_of_ne hyy.1 (fun h => hcGR (h ▸ hy))
      have : y1 ≤ y := Finset.min'_le _ y (by simp only [Finset.mem_filter]; exact ⟨hy, hyc⟩)
      exact absurd (lt_of_le_of_lt hyy.2 hz.2.2) (not_lt.mpr this)
    · have hGRe : ∀ y ∈ GR, False := by
        intro y hy
        rcases lt_trichotomy y c with h | h | h
        · exact h1 ⟨y, by simp only [Finset.mem_filter]; exact ⟨hy, h⟩⟩
        · exact hcGR (h ▸ hy)
        · exact h2 ⟨y, by simp only [Finset.mem_filter]; exact ⟨hy, h⟩⟩
      have : (freeL σ).erase c ⊆ W := by
        intro z hz
        simp only [Finset.mem_erase] at hz
        simp only [hW, Finset.mem_filter]
        exact ⟨hz.2, hz.1, fun y hy => (hGRe y hy).elim⟩
      refine le_trans ?_ (Finset.card_le_card this)
      have := Finset.pred_card_le_card_erase (s := freeL σ) (a := c)
      omega
  calc T - k ≤ W.card - Addr.card := by omega
    _ ≤ (W \ Addr).card := Finset.le_card_sdiff _ _
    _ ≤ _ := Finset.card_le_card hsub
end Bad
section Agg
open scoped Classical
variable {N : ℕ} (σ : PartialLabel N) (G Y : SimpleGraph (Fin N))
  (t : ProbeTree (Fin N × ℕ) (Fin N) Bool)
theorem near_count (T : ℕ) :
    ((Ext σ).filter (NearP σ Y T)).card * (freeL σ).card ≤
      (nonIso Y).card * (nonIso Y).card * ((2 * T + 1) * (Ext σ).card) := by
  set P := (nonIso Y ×ˢ nonIso Y).filter (fun p => p.1 ≠ p.2)
  have hsub : (Ext σ).filter (NearP σ Y T) ⊆ P.biUnion (fun p =>
      (Ext σ).filter (fun π => π p.2 ∉ fixedSeed σ ∧ btw σ (π p.1) (π p.2) < T)) := by
    intro π hπ
    simp only [Finset.mem_filter] at hπ
    obtain ⟨hE, v, w, hv, hw, hvw, hs, hb⟩ := hπ
    simp only [Finset.mem_biUnion, Finset.mem_filter, P, Finset.mem_product]
    exact ⟨(v, w), ⟨⟨hv, hw⟩, hvw⟩, hE, hs, hb⟩
  calc _ ≤ (P.biUnion (fun p =>
      (Ext σ).filter (fun π => π p.2 ∉ fixedSeed σ ∧ btw σ (π p.1) (π p.2) < T))).card *
        (freeL σ).card := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ P, ((Ext σ).filter (fun π => π p.2 ∉ fixedSeed σ ∧
          btw σ (π p.1) (π p.2) < T)).card) * (freeL σ).card :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ P, ((Ext σ).filter (fun π => π p.2 ∉ fixedSeed σ ∧
          btw σ (π p.1) (π p.2) < T)).card * (freeL σ).card := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ P, (2 * T + 1) * (Ext σ).card := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [P, Finset.mem_filter] at hp
        exact near_pair_count σ p.1 p.2 hp.2 T
    _ = P.card * ((2 * T + 1) * (Ext σ).card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (nonIso Y).card * (nonIso Y).card * ((2 * T + 1) * (Ext σ).card) := by
        apply Nat.mul_le_mul_right
        rw [← Finset.card_product]
        exact Finset.card_filter_le _ _
theorem mem_take_mono {α : Type} (l : List α) {j k : ℕ} (hjk : j ≤ k) {a : α}
    (h : a ∈ l.take j) : a ∈ l.take k := by
  rw [List.mem_take_iff_getElem] at h ⊢
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩
theorem fresh_cover (q T : ℕ) (hlen : ∀ π, (Hs G t π).length ≤ q) (π : Equiv.Perm (Fin N))
    (hE : π ∈ Ext σ) (hF : FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) (Hs G t π))
    (hN : ¬ NearP σ Y T π) : ∃ k < q, ∃ w ∈ nonIso Y, π ∈ BadKW σ G Y t T k w := by
  set H := Hs G t π
  let P : ℕ → Prop := fun k => ∃ e, H[k]? = some e ∧ e.1.1 ∉ (fixedSeed σ : Set (Fin N)) ∧
    (∀ old ∈ H.take k, e.1.1 ≠ old.2) ∧ ∃ v, Y.Adj (π.symm e.1.1) v
  have hex : ∃ k, P k := by
    obtain ⟨k, e, h1, h2, h3, h4⟩ := hF
    exact ⟨k, e, h1, h2, h3, h4⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨e, he, hns, hfr, v, hv⟩ := Nat.find_spec hex
  have hk0q : k0 < q := by
    have : k0 < H.length := by
      by_contra hc; push Not at hc; rw [List.getElem?_eq_none hc] at he; cases he
    exact lt_of_lt_of_le this (hlen π)
  refine ⟨k0, hk0q, π.symm e.1.1, ?_, ?_⟩
  · unfold nonIso; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv⟩
  unfold BadKW
  simp only [Finset.mem_filter, Equiv.apply_symm_apply]
  refine ⟨hE, hN, ?_, e, he, rfl, hns, ?_⟩
  · unfold nonIso; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv⟩
  intro old hold
  refine ⟨hfr old hold, ?_⟩
  intro heq
  obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem hold
  have hjb : j < k0 ∧ j < H.length := by
    have hHl : H.length = (Hs G t π).length := rfl
    have := hj; rw [List.length_take] at this; omega
  rw [List.getElem_take] at hjo
  have hPj : P j := by
    refine ⟨old, by rw [List.getElem?_eq_getElem hjb.2]; exact congrArg some hjo, ?_, ?_, ?_⟩
    · rw [← heq]; exact hns
    · intro old' hold'
      rw [← heq]; exact hfr old' (mem_take_mono H (le_of_lt hjb.1) hold')
    · rw [← heq]; exact ⟨v, hv⟩
  exact Nat.find_min hex hjb.1 hPj
theorem fresh_count (hGY : G ≤ Y) (q T : ℕ) (hlen : ∀ π, (Hs G t π).length ≤ q) (hT : q < T)
    (hTf : T + 1 ≤ (freeL σ).card) :
    (((Ext σ).filter (fun π => FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) (Hs G t π))).card : ℝ) ≤
      (Ext σ).card * (((nonIso Y).card : ℝ) * (nonIso Y).card * (2 * T + 1) / (freeL σ).card +
        q * (nonIso Y).card / ((T : ℝ) - q)) := by
  set FN := (Ext σ).filter (fun π => FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) (Hs G t π))
  have hcov : FN ⊆ (Ext σ).filter (NearP σ Y T) ∪
      (Finset.range q).biUnion (fun k => (nonIso Y).biUnion (fun w => BadKW σ G Y t T k w)) := by
    intro π hπ
    simp only [FN, Finset.mem_filter] at hπ
    by_cases hN : NearP σ Y T π
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ.1, hN⟩)
    · apply Finset.mem_union_right
      obtain ⟨k, hk, w, hw, hb⟩ := fresh_cover σ G Y t q T hlen π hπ.1 hπ.2 hN
      simp only [Finset.mem_biUnion, Finset.mem_range]
      exact ⟨k, hk, w, hw, hb⟩
  have hF0 : (0 : ℝ) < (freeL σ).card := by
    have : 0 < (freeL σ).card := by omega
    exact_mod_cast this
  have hTq : (0 : ℝ) < (T : ℝ) - q := by
    have : (q : ℝ) < T := by exact_mod_cast hT
    linarith
  have hnear : (((Ext σ).filter (NearP σ Y T)).card : ℝ) ≤
      (Ext σ).card * ((nonIso Y).card * (nonIso Y).card * (2 * T + 1) / (freeL σ).card) := by
    have h := near_count σ Y T
    rw [mul_div_assoc', le_div_iff₀ hF0]
    have h' : ((((Ext σ).filter (NearP σ Y T)).card * (freeL σ).card : ℕ) : ℝ) ≤
        (((nonIso Y).card * (nonIso Y).card * ((2 * T + 1) * (Ext σ).card) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith [h']
  have hbad : ∀ k < q, ∀ w, ((BadKW σ G Y t T k w).card : ℝ) ≤ (Ext σ).card / ((T : ℝ) - q) := by
    intro k hk w
    have h := badkw_card σ G Y t T k w (fun π hπ => valid_card σ G Y t hGY T k w hTf π hπ)
    rw [le_div_iff₀ hTq]
    have h1 : ((BadKW σ G Y t T k w).card : ℝ) * ((T - k : ℕ) : ℝ) ≤ (Ext σ).card := by
      exact_mod_cast h
    have h2 : (T : ℝ) - q ≤ ((T - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (k : ℝ) ≤ q := by exact_mod_cast le_of_lt hk
      linarith
    have h3 : (0 : ℝ) ≤ (BadKW σ G Y t T k w).card := Nat.cast_nonneg _
    nlinarith
  calc (FN.card : ℝ) ≤ (((Ext σ).filter (NearP σ Y T) ∪
      (Finset.range q).biUnion (fun k => (nonIso Y).biUnion (fun w => BadKW σ G Y t T k w))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov
    _ ≤ (((Ext σ).filter (NearP σ Y T)).card : ℝ) +
        ∑ k ∈ Finset.range q, ∑ w ∈ nonIso Y, ((BadKW σ G Y t T k w).card : ℝ) := by
        have h1 := Finset.card_union_le ((Ext σ).filter (NearP σ Y T))
          ((Finset.range q).biUnion (fun k => (nonIso Y).biUnion (fun w => BadKW σ G Y t T k w)))
        have h2 : ((Finset.range q).biUnion (fun k => (nonIso Y).biUnion
            (fun w => BadKW σ G Y t T k w))).card ≤
            ∑ k ∈ Finset.range q, ∑ w ∈ nonIso Y, (BadKW σ G Y t T k w).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => Finset.card_biUnion_le)
        have : (((Ext σ).filter (NearP σ Y T) ∪
            (Finset.range q).biUnion (fun k => (nonIso Y).biUnion (fun w => BadKW σ G Y t T k w))).card)
            ≤ ((Ext σ).filter (NearP σ Y T)).card +
              ∑ k ∈ Finset.range q, ∑ w ∈ nonIso Y, (BadKW σ G Y t T k w).card := by omega
        exact_mod_cast this
    _ ≤ (Ext σ).card * ((nonIso Y).card * (nonIso Y).card * (2 * T + 1) / (freeL σ).card) +
        ∑ k ∈ Finset.range q, ∑ w ∈ nonIso Y, ((Ext σ).card / ((T : ℝ) - q)) := by
        gcongr with k hk w hw
        exact hbad k (Finset.mem_range.mp hk) w
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
end Agg
section Prob
open scoped Classical
variable {N : ℕ} (σ : PartialLabel N) (G Y : SimpleGraph (Fin N))
theorem prob_bound (hGY : G ≤ Y) (q T : ℕ)
    (A : RandomQuery (Fin N × ℕ) (Fin N) (Finset (Fin N))) (hA : A.budget q) (hT : q < T)
    (hTf : T + 1 ≤ (freeL σ).card) :
    extensionMean σ (fun π => traceProbability A (anyGraphQuery G π) (fixedSeed σ)
      (fun history => FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) history ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N)) history)) ≤
    ((nonIso Y).card : ℝ) * (nonIso Y).card * (2 * T + 1) / (freeL σ).card +
        q * (nonIso Y).card / ((T : ℝ) - q) := by
  set ε := ((nonIso Y).card : ℝ) * (nonIso Y).card * (2 * T + 1) / (freeL σ).card +
        q * (nonIso Y).card / ((T : ℝ) - q) with hε
  have hTq : (0 : ℝ) < (T : ℝ) - q := by
    have : (q : ℝ) < T := by exact_mod_cast hT
    linarith
  have hε0 : 0 ≤ ε := by positivity
  set FNr : Bits A.coins → Equiv.Perm (Fin N) → Prop := fun r π =>
    FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
      ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π))
  have hsub : ∀ π, ∀ r, (FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
      ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)) ∨
      ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π))) → FNr r π := by
    intro π r h
    rcases h with h | h
    · exact h
    · by_contra hF
      exact h (rooted_of_not_fresh G Y hGY π _ _
        (transcript_spec _ _) hF)
  have hcount : ∀ r, (((Ext σ).filter (FNr r)).card : ℝ) ≤ (Ext σ).card * ε := by
    intro r
    have := fresh_count σ G Y (A.tree (fixedSeed σ) r) hGY q T
      (fun π => hA (fixedSeed σ) r (anyGraphQuery G π)) hT hTf
    exact this
  unfold extensionMean traceProbability
  rw [← Finset.sum_div]
  have hE : (Finset.univ.filter (Extends σ)) = Ext σ := rfl
  simp only [hE]
  rcases Nat.eq_zero_or_pos (Ext σ).card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; exact hε0
  have hpos' : (0 : ℝ) < (Ext σ).card := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have h2 : (0 : ℝ) < 2 ^ A.coins := by positivity
  rw [div_le_iff₀ h2]
  calc (∑ π ∈ Ext σ, ((Finset.univ.filter fun r => (FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)) ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)))).card : ℝ))
      ≤ ∑ π ∈ Ext σ, ((Finset.univ.filter fun r => FNr r π).card : ℝ) := by
        apply Finset.sum_le_sum
        intro π _
        exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun r _ => hsub π r))
    _ = ∑ r : Bits A.coins, (((Ext σ).filter (FNr r)).card : ℝ) := by
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
    _ ≤ ∑ r : Bits A.coins, ((Ext σ).card * ε) := Finset.sum_le_sum (fun r _ => hcount r)
    _ = ε * (Ext σ).card * 2 ^ A.coins := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; ring
end Prob
section Final
theorem traceProbability_le_one {Q Ans Input : Type} (A : RandomQuery Q Ans Input)
    (O : Q → Ans) (input : Input) (E : List (Q × Ans) → Prop) :
    traceProbability A O input E ≤ 1 := by
  classical
  unfold traceProbability
  rw [div_le_one (by positivity)]
  have : (Finset.univ.filter fun r => E ((A.tree input r).transcript O)).card ≤ 2 ^ A.coins := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  calc (((Finset.univ.filter fun r => E ((A.tree input r).transcript O)).card : ℕ) : ℝ)
      ≤ ((2 ^ A.coins : ℕ) : ℝ) := by exact_mod_cast this
    _ = 2 ^ A.coins := by push_cast; ring
theorem extensionMean_le_one {N : ℕ} (σ : PartialLabel N) (f : Equiv.Perm (Fin N) → ℝ)
    (hf : ∀ π, f π ≤ 1) : extensionMean σ f ≤ 1 := by
  classical
  unfold extensionMean
  rcases Nat.eq_zero_or_pos (Finset.univ.filter (Extends σ)).card with h0 | hpos
  · rw [h0]; simp
  rw [div_le_one (by exact_mod_cast hpos)]
  calc ∑ π ∈ Finset.univ.filter (Extends σ), f π ≤ ∑ π ∈ Finset.univ.filter (Extends σ), (1 : ℝ) :=
        Finset.sum_le_sum (fun π _ => hf π)
    _ = _ := by simp
theorem zero_budget_aux {N : ℕ} (σ : PartialLabel N) (G Y : SimpleGraph (Fin N)) (hGY : G ≤ Y)
    (A : RandomQuery (Fin N × ℕ) (Fin N) (Finset (Fin N))) (hA : A.budget 0)
    (π : Equiv.Perm (Fin N)) (r : Bits A.coins) : ¬ (FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)) ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π))) := by
    have hlen : ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)).length ≤ 0 :=
      hA (fixedSeed σ) r (anyGraphQuery G π)
    have hnil : (A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π) = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hF : ¬ FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)) := by
      rw [hnil]; rintro ⟨k, e, he, _⟩; simp at he
    rintro (h | h)
    · exact hF h
    · exact h (rooted_of_not_fresh G Y hGY π _ _ (transcript_spec _ _) hF)
theorem zero_budget {N : ℕ} (σ : PartialLabel N) (G Y : SimpleGraph (Fin N)) (hGY : G ≤ Y)
    (A : RandomQuery (Fin N × ℕ) (Fin N) (Finset (Fin N))) (hA : A.budget 0) :
    extensionMean σ (fun π => traceProbability A (anyGraphQuery G π) (fixedSeed σ)
      (fun history => FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) history ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N)) history)) ≤ 0 := by
  classical
  have h0 : ∀ π, traceProbability A (anyGraphQuery G π) (fixedSeed σ)
      (fun history => FreshNonisolated Y π (fixedSeed σ : Set (Fin N)) history ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N)) history) = 0 := by
    intro π
    have hfalse : ∀ r, ¬ (FreshNonisolated Y π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π)) ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set (Fin N))
        ((A.tree (fixedSeed σ) r).transcript (anyGraphQuery G π))) := by
      intro r
      exact zero_budget_aux σ G Y hGY A hA π r
    unfold traceProbability
    simp only [hfalse]; simp
  unfold extensionMean
  simp [h0]
theorem final_ineq (a M T F q : ℝ) (ha : 16 ≤ a) (hq1 : 1 ≤ q) (hqa : q < a ^ 2) (hM0 : 0 ≤ M)
    (hM : M ≤ a ^ 3) (hF : a ^ 15 / 2 ≤ F) (hT1 : a ^ 6 ≤ T) (hT2 : T ≤ a ^ 6 + 1) :
    M * M * (2 * T + 1) / F + q * M / (T - q) ≤ q * (a ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have ha6 : 3 ≤ a ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ha 6]
  have ha2 : a ^ 2 ≤ a ^ 6 / 2 := by
    have : a ^ 6 = a ^ 2 * a ^ 4 := by ring
    have h4 : 2 ≤ a ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ha 4]
    nlinarith [pow_pos ha0 2]
  have hF0 : 0 < a ^ 15 / 2 := by positivity
  have h1 : M * M * (2 * T + 1) / F ≤ a ^ 3 * a ^ 3 * (3 * a ^ 6) / (a ^ 15 / 2) := by
    apply div_le_div₀ (by positivity) _ hF0 hF
    have hT0 : 0 ≤ 2 * T + 1 := by nlinarith
    calc M * M * (2 * T + 1) ≤ a ^ 3 * a ^ 3 * (2 * T + 1) := by
          apply mul_le_mul_of_nonneg_right _ hT0
          exact mul_le_mul hM hM hM0 (by positivity)
      _ ≤ a ^ 3 * a ^ 3 * (3 * a ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have h1' : a ^ 3 * a ^ 3 * (3 * a ^ 6) / (a ^ 15 / 2) = 6 / a ^ 3 := by
    field_simp <;> ring
  have hTq : a ^ 6 / 2 ≤ T - q := by linarith
  have h2 : q * M / (T - q) ≤ q * a ^ 3 / (a ^ 6 / 2) := by
    apply div_le_div₀ (by positivity) _ (by positivity) hTq
    exact mul_le_mul_of_nonneg_left hM (by linarith)
  have h2' : q * a ^ 3 / (a ^ 6 / 2) = 2 * q / a ^ 3 := by
    field_simp <;> ring
  have h3 : 6 / a ^ 3 + 2 * q / a ^ 3 ≤ q * (a ^ 2)⁻¹ := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    have : q * (a ^ 2)⁻¹ * a ^ 3 = q * a := by field_simp
    rw [this]; nlinarith
  linarith
theorem seed_card {N : ℕ} (σ : PartialLabel N) (U : Set (Fin N))
    (hσ : ∀ v, (σ.val v).isSome ↔ v ∈ U) : (fixedSeed σ).card ≤ U.ncard := by
  classical
  have hsub : fixedSeed σ ⊆ U.toFinset.image (fun v => (σ.val v).getD v) := by
    intro y hy
    unfold fixedSeed at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨v, hv⟩ := hy
    simp only [Finset.mem_image, Set.mem_toFinset]
    refine ⟨v, (hσ v).mp (by rw [hv]; rfl), by rw [hv]; rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Set.ncard_eq_toFinset_card']
end Final
def WF (t : TreeShape) : Prop := 1 ≤ t.size ∧ ∀ e ∈ t.edges, e.1 < t.size ∧ e.2 < t.size
theorem pc_bound : ∀ (ts : List TreeShape) (offset : ℕ), 1 ≤ offset → (∀ t ∈ ts, WF t) →
    ∀ e ∈ (placeChildren offset ts).1, e.1 < offset + (ts.map TreeShape.size).sum ∧
      e.2 < offset + (ts.map TreeShape.size).sum
  | [], _, _, _ => by simp [placeChildren]
  | t :: ts, offset, hoff, hwf => by
    intro e he
    have ht := hwf t (by simp)
    have ih := pc_bound ts (offset + t.size) (by omega) (fun t' h' => hwf t' (by simp [h']))
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    simp only [List.map_cons, List.sum_cons]
    have hts := ht.1
    rcases he with rfl | ⟨e', he', rfl⟩ | he
    · simp only; constructor <;> omega
    · have := ht.2 e' he'
      simp only; constructor <;> omega
    · have := ih e he
      constructor <;> omega
theorem treeNode_wf (m : Bool) (cs : List TreeShape) (h : ∀ t ∈ cs, WF t) : WF (treeNode m cs) := by
  refine ⟨by simp [treeNode], ?_⟩
  intro e he
  have := pc_bound cs 1 le_rfl h e he
  simpa [treeNode] using this
theorem treeNode_size (m : Bool) (cs : List TreeShape) :
    (treeNode m cs).size = 1 + (cs.map TreeShape.size).sum := rfl
theorem pd_wf (b : ℕ) (atts : List TreeShape) (h : ∀ t ∈ atts, WF t) :
    ∀ D, WF (perfectDecorated b atts D)
  | 0 => treeNode_wf true [] (by simp)
  | D + 1 => by
    unfold perfectDecorated
    apply treeNode_wf
    intro t ht
    rcases List.mem_append.mp ht with h1 | h1
    · rw [List.eq_of_mem_replicate h1]; exact pd_wf b atts h D
    · exact h t h1
theorem pd_size (b : ℕ) (atts : List TreeShape) :
    ∀ D, (perfectDecorated b atts D).size ≤ (b + 1) ^ D * (1 + (atts.map TreeShape.size).sum)
  | 0 => by
    unfold perfectDecorated; rw [treeNode_size]; simp
  | D + 1 => by
    unfold perfectDecorated
    rw [treeNode_size]
    have ih := pd_size b atts D
    simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    set s := (atts.map TreeShape.size).sum
    have h1 : 1 ≤ (b + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    calc 1 + (b * (perfectDecorated b atts D).size + s)
        ≤ 1 + (b * ((b + 1) ^ D * (1 + s)) + s) := by gcongr
      _ = (1 + s) + b * ((b + 1) ^ D * (1 + s)) := by ring
      _ ≤ (b + 1) ^ D * (1 + s) + b * ((b + 1) ^ D * (1 + s)) := by
          gcongr; exact Nat.le_mul_of_pos_left _ h1
      _ = (b + 1) ^ (D + 1) * (1 + s) := by ring
theorem treeList_wf (n : ℕ) : ∀ k, ∀ t ∈ treeList n k, WF t
  | 0 => by simp [treeList]
  | k + 1 => by
    intro t ht
    simp only [treeList, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact treeList_wf n k t ht
    · apply pd_wf
      intro t' ht'
      simp only [List.mem_flatMap, List.mem_replicate] at ht'
      obtain ⟨t0, ht0, _, rfl⟩ := ht'
      exact treeList_wf n k t0 ht0
theorem treeList_sum_succ (n k : ℕ) :
    ((treeList n (k + 1)).map TreeShape.size).sum = ((treeList n k).map TreeShape.size).sum +
      (perfectDecorated (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate (Nat.sqrt n) {t with marked := []}) (depth n (k + 1))).size := by
  simp [treeList]
theorem flatMap_rep_sum (s : ℕ) (l : List TreeShape) :
    ((l.flatMap fun t => List.replicate s {t with marked := []}).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
    ring
theorem flatMap_rep_sum' (s : ℕ) (l : List TreeShape) :
    ((l.flatMap fun t => List.replicate s t).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
    ring
theorem treeList_size_bound (n Dm : ℕ) (hn : Nat.sqrt n + 1 ≤ 2 * n)
    (hD : ∀ j, 1 ≤ j → j ≤ Nat.sqrt n → depth n j ≤ Dm) :
    ∀ k, k ≤ Nat.sqrt n →
      1 + Nat.sqrt n * ((treeList n k).map TreeShape.size).sum ≤ (2 * n) ^ (k * (Dm + 1))
  | 0, _ => by simp [treeList]
  | k + 1, hk => by
    have ih := treeList_size_bound n Dm hn hD k (by omega)
    rw [treeList_sum_succ]
    set s := Nat.sqrt n
    set Z := ((treeList n k).map TreeShape.size).sum
    have hp := pd_size (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate s {t with marked := []}) (depth n (k + 1))
    rw [flatMap_rep_sum] at hp
    have hdeg : degree n (k + 1) - 1 + 1 ≤ 2 * n := by unfold degree; omega
    have hX : 1 ≤ 2 * n := by omega
    have hdep : depth n (k + 1) ≤ Dm := hD (k + 1) (by omega) hk
    have h2 : (degree n (k + 1) - 1 + 1) ^ depth n (k + 1) ≤ (2 * n) ^ Dm :=
      (Nat.pow_le_pow_left hdeg _).trans (Nat.pow_le_pow_right hX hdep)
    set P := (perfectDecorated (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate s {t with marked := []}) (depth n (k + 1))).size with hPdef
    have hP : P ≤ (2 * n) ^ Dm * (1 + s * Z) := hp.trans (Nat.mul_le_mul_right _ h2)
    calc 1 + s * (Z + P) = (1 + s * Z) + s * P := by ring
      _ ≤ (1 + s * Z) + s * ((2 * n) ^ Dm * (1 + s * Z)) := by gcongr
      _ = (1 + s * (2 * n) ^ Dm) * (1 + s * Z) := by ring
      _ ≤ (2 * n) ^ (Dm + 1) * (2 * n) ^ (k * (Dm + 1)) := by
          apply Nat.mul_le_mul _ ih
          rw [pow_succ]
          have : 1 ≤ (2 * n) ^ Dm := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ = (2 * n) ^ ((k + 1) * (Dm + 1)) := by rw [← pow_add]; ring_nf
theorem forestSize_eq (n : ℕ) :
    forestSize n = Nat.sqrt n * ((treeList n (Nat.sqrt n - 1)).map TreeShape.size).sum := by
  unfold forestSize baseForest
  exact flatMap_rep_sum' _ _
theorem forestSize_bound (n Dm : ℕ) (hn : Nat.sqrt n + 1 ≤ 2 * n)
    (hD : ∀ j, 1 ≤ j → j ≤ Nat.sqrt n → depth n j ≤ Dm) :
    1 + forestSize n ≤ (2 * n) ^ (Nat.sqrt n * (Dm + 1)) := by
  rw [forestSize_eq]
  refine (treeList_size_bound n Dm hn hD (Nat.sqrt n - 1) (by omega)).trans ?_
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_right; omega
theorem decorationEdges_bound (n NB : ℕ) :
    ∀ e ∈ decorationEdges n NB, e.1 < nonisolatedSize n NB ∧ e.2 < nonisolatedSize n NB := by
  intro e he
  unfold decorationEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨u, hu, e', he', rfl⟩ := he
  have hwf : ∀ t ∈ baseForest n, WF t := by
    intro t ht
    unfold baseForest at ht
    simp only [List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨t0, ht0, _, h⟩ := ht
    rw [h]; exact treeList_wf n _ t0 ht0
  have hb := pc_bound (baseForest n) 1 le_rfl hwf e' he'
  have hF : (baseForest n).map TreeShape.size = (baseForest n).map TreeShape.size := rfl
  unfold nonisolatedSize
  have hfs : forestSize n = ((baseForest n).map TreeShape.size).sum := rfl
  rw [← hfs] at hb
  have key : ∀ j, j < 1 + forestSize n →
      (if j = 0 then u else NB + u * forestSize n + j - 1) < NB * (1 + forestSize n) := by
    intro j hj
    split_ifs with h0
    · nlinarith
    · have : u * forestSize n + forestSize n ≤ NB * forestSize n := by
        have := Nat.mul_le_mul_right (forestSize n) (show u + 1 ≤ NB by omega)
        linarith
      rw [Nat.mul_add, Nat.mul_one]
      omega
  exact ⟨key _ hb.1, key _ hb.2⟩
theorem yes_nonIso_lt (n NB : ℕ) (B : SimpleGraph (Fin NB)) (v u : Fin (2 ^ bits n))
    (h : (yesGraph n NB B).Adj v u) : v.val < nonisolatedSize n NB := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨hv, _, _⟩ | h | h
  · unfold nonisolatedSize
    have : NB ≤ NB * (1 + forestSize n) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact (decorationEdges_bound n NB _ h).1
  · exact (decorationEdges_bound n NB _ h).2
section Main
theorem card_lt_le (K m : ℕ) : (Finset.univ.filter (fun v : Fin K => v.val < m)).card ≤ m := by
  have : (Finset.univ.filter (fun v : Fin K => v.val < m)).card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun v => v.val)
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      simpa using hv
    · intro v _ w _ h; exact Fin.ext h
  simpa using this
theorem lemma42_main (n : ℕ) (hn : 484 ≤ n) (hadm : Admissible n) (NB : ℕ)
    (B : SimpleGraph (Fin NB)) (hB : BaseConditions n NB B) (U : Set (Fin (2 ^ bits n)))
    (σ : PartialLabel (2 ^ bits n)) (hU : U.ncard ≤ 2 ^ bits n / 2)
    (hσ : ∀ v, (σ.val v).isSome ↔ v ∈ U)
    (G : SimpleGraph (Fin (2 ^ bits n))) (hG : G = yesGraph n NB B ∨ G = noGraph n NB B U)
    (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n)) (Finset (Fin (2 ^ bits n))))
    (hA : A.budget q) :
    extensionMean σ (fun π => traceProbability A (anyGraphQuery G π) (fixedSeed σ)
      (fun history => FreshNonisolated (yesGraph n NB B) π (fixedSeed σ : Set _) history ∨
        ¬ RootedAddresses G π (fixedSeed σ : Set _) history)) ≤
      q * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) := by
  have hGY : G ≤ yesGraph n NB B := by
    rcases hG with rfl | rfl
    · exact le_rfl
    · exact fun u v h => h.1
  obtain ⟨hn1, hss, hdep, hbits⟩ := hadm
  set L := logN n with hLdef
  set E := (n : ℝ) ^ 3 * L ^ 2 with hEdef
  set a := (2 : ℝ) ^ E with hadef
  set s := Nat.sqrt n with hsdef
  have hs22 : 22 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hnR : (n : ℝ) = (s : ℝ) * s := by exact_mod_cast hss.symm
  have hsqrt : Real.sqrt n = s := by rw [hnR]; exact Real.sqrt_mul_self (Nat.cast_nonneg _)
  have hs22R : (22 : ℝ) ≤ s := by exact_mod_cast hs22
  have hL1 : 1 ≤ L := by
    show 1 ≤ Real.logb 2 n
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one]; exact_mod_cast (show 2 ≤ n by omega)
  have hnR1 : (484 : ℝ) ≤ n := by exact_mod_cast hn
  have hE4 : 4 ≤ E := by
    have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have h2 : (4 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hnR1 3
      linarith
    nlinarith
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (E * k) = a ^ k := fun k => by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have ha16 : 16 ≤ a := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ 2 ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE4
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    linarith
  have ha0 : 0 < a := by linarith
  have hN : ((2 ^ bits n : ℕ) : ℝ) = a ^ 15 := by
    rw [← hpow 15, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hbits]
    congr 1; push_cast; ring
  set Dm := depth n s with hDmdef
  have hD : ∀ j, 1 ≤ j → j ≤ s → depth n j ≤ Dm := by
    intro j _ hjs
    unfold depth
    apply Nat.floor_le_floor
    have : (j : ℝ) ≤ s := by exact_mod_cast hjs
    have hpos : 0 ≤ 10 * (n : ℝ) * Real.sqrt n * L := by
      have : 0 ≤ L := by linarith
      positivity
    nlinarith
  have hDm : (Dm : ℝ) = s * 10 * n * Real.sqrt n * L := hdep s (by omega) le_rfl
  have hfs := forestSize_bound n Dm (by nlinarith) hD
  have h2n : (2 * (n : ℝ)) = 2 ^ (1 + L) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hLdef, logN,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hexp : (1 + L) * ((s * (Dm + 1) : ℕ) : ℝ) ≤ E := by
    have hX : 1 ≤ (s : ℝ) ^ 4 * L :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hL1
    push_cast
    calc (1 + L) * ((s : ℝ) * (Dm + 1)) = (1 + L) * (s * (10 * ((s : ℝ) ^ 4 * L) + 1)) := by
          rw [hDm, hnR] at *; rw [hsqrt]; ring
      _ ≤ (2 * L) * (s * (11 * ((s : ℝ) ^ 4 * L))) := by
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 22 * (s : ℝ) ^ 5 * L ^ 2 := by ring
      _ ≤ s * (s : ℝ) ^ 5 * L ^ 2 := by gcongr
      _ = E := by rw [hEdef, hnR]; ring
  have hfsR : (1 + forestSize n : ℝ) ≤ a := by
    have h1 : ((1 + forestSize n : ℕ) : ℝ) ≤ (((2 * n) ^ (s * (Dm + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hfs
    push_cast at h1
    rw [h2n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact hexp
  have hNB : (NB : ℝ) ≤ a ^ 2 := by
    have h := hB.2.2.2.1
    rw [show 2 * (n : ℝ) ^ 3 * logN n ^ 2 = E * ((2 : ℕ) : ℝ) by rw [hEdef, hLdef]; push_cast; ring,
      hpow 2] at h
    exact h
  have hM : ((nonIso (yesGraph n NB B)).card : ℝ) ≤ a ^ 3 := by
    have hsub : nonIso (yesGraph n NB B) ⊆
        Finset.univ.filter (fun v : Fin (2 ^ bits n) => v.val < nonisolatedSize n NB) := by
      intro v hv
      unfold nonIso at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨u, hu⟩ := hv
      exact yes_nonIso_lt n NB B v u hu
    have h1 := (Finset.card_le_card hsub).trans (card_lt_le _ _)
    have h2 : ((nonIso (yesGraph n NB B)).card : ℝ) ≤ (nonisolatedSize n NB : ℝ) := by
      exact_mod_cast h1
    unfold nonisolatedSize at h2
    push_cast at h2
    calc _ ≤ (NB : ℝ) * (1 + forestSize n) := h2
      _ ≤ a ^ 2 * a := by
          apply mul_le_mul hNB hfsR (by positivity) (by positivity)
      _ = a ^ 3 := by ring
  have hFree : a ^ 15 / 2 ≤ ((freeL σ).card : ℝ) := by
    have hc := seed_card σ U hσ
    have hcard : (freeL σ).card = 2 ^ bits n - (fixedSeed σ).card := by
      unfold freeL
      rw [Finset.card_univ_diff, Fintype.card_fin]
    have h1 : 2 ^ bits n ≤ 2 * (freeL σ).card := by
      rw [hcard]; have := Nat.div_mul_le_self (2 ^ bits n) 2; omega
    have h2 : (((2 ^ bits n : ℕ)) : ℝ) ≤ 2 * ((freeL σ).card : ℝ) := by exact_mod_cast h1
    rw [hN] at h2; linarith
  have hrhs : (q : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) = q * (a ^ 2)⁻¹ := by
    congr 1
    rw [show -2 * (n : ℝ) ^ 3 * logN n ^ 2 = -(E * ((2 : ℕ) : ℝ)) by rw [hEdef, hLdef]; push_cast; ring,
      Real.rpow_neg (by norm_num), hpow 2]
  rw [hrhs]
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · subst hq0
    have := zero_budget σ G (yesGraph n NB B) hGY A hA
    simp only [Nat.cast_zero, zero_mul]; exact this
  by_cases hqa : a ^ 2 ≤ (q : ℝ)
  · have h1 : 1 ≤ (q : ℝ) * (a ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    refine le_trans ?_ h1
    exact extensionMean_le_one σ _ (fun π => traceProbability_le_one _ _ _ _)
  push Not at hqa
  set T := ⌈a ^ 6⌉₊ with hTdef
  have hT1 : a ^ 6 ≤ T := Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ a ^ 6 + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have ha26 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hqT : q < T := by
    have : (q : ℝ) < T := by linarith
    exact_mod_cast this
  have hTF : T + 1 ≤ (freeL σ).card := by
    have h9 : 16 ≤ a ^ 9 := le_trans ha16 (le_self_pow₀ (by linarith) (by norm_num))
    have h6 : 1 ≤ a ^ 6 := one_le_pow₀ (by linarith)
    have : (T : ℝ) + 1 ≤ (freeL σ).card := by
      have : a ^ 15 = a ^ 6 * a ^ 9 := by ring
      nlinarith
    exact_mod_cast this
  have hpb := prob_bound σ G (yesGraph n NB B) hGY q T A hA hqT hTF
  refine hpb.trans ?_
  exact final_ineq a _ T _ q ha16 (by exact_mod_cast hq1) hqa (Nat.cast_nonneg _) hM hFree hT1 hT2
end Main
end SignFreeOracle.Separation.LocalExpl
open SignFreeOracle.Separation QAlgorithms.Complexity
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))) (σ : PartialLabel (2 ^ bits n)),
      U.ncard ≤ 2 ^ bits n / 2 → (∀ v, (σ.val v).isSome ↔ v ∈ U) →
    ∀ (G : SimpleGraph (Fin (2 ^ bits n))), G = yesGraph n NB B ∨ G = noGraph n NB B U →
    ∀ (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n))
        (Finset (Fin (2 ^ bits n)))), A.budget q →
      extensionMean σ (fun π => traceProbability A (anyGraphQuery G π) (fixedSeed σ)
        (fun history => FreshNonisolated (yesGraph n NB B) π (fixedSeed σ : Set _) history ∨
          ¬ RootedAddresses G π (fixedSeed σ : Set _) history)) ≤
        q * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) :=
  ⟨484, fun n hn hadm NB B hB U σ hU hσ G hG q A hA =>
    SignFreeOracle.Separation.LocalExpl.lemma42_main n hn hadm NB B hB U σ hU hσ G hG q A hA⟩
