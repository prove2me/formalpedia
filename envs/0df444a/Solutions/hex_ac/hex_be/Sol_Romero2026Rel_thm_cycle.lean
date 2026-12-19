-- Prove2me | solution 1 for Romero2026Rel.thm_cycle
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:20:39.292534+00:00
-- url     : https://prove2.me/submissions/97eed5bc-f77b-4552-ab4d-a416815c2ef0

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib

open Finset Romero2026Rel
open scoped Classical

private lemma deg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = G.degree v := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

private lemma edgeSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private lemma connected_card_edgeFinset_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) : n - 1 ≤ G.edgeFinset.card := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  have hTcard := hT.card_edgeFinset
  rw [Fintype.card_fin] at hTcard
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have hle_card := Finset.card_le_card hsub
  omega

private lemma rel2_small_local {n m : ℕ} (hm : m ≤ n) (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n m) (p : ℝ) :
    relΩ (shocks2 G) G p = p ^ numShocks2 G := by
  rcases hG with ⟨hconn, hcard⟩
  rw [edgeSet_ncard_eq] at hcard
  unfold relΩ numShocks2
  rw [Finset.sum_eq_single (∅ : Finset (Finset (Sym2 (Fin n))))]
  · have hafter : afterShocks G ∅ = G := by
      unfold afterShocks
      simp
    simp [hafter, hconn]
  · intro A hA hAne
    have hnot : ¬ (afterShocks G A).Connected := by
      intro hc
      have hge := connected_card_edgeFinset_ge (afterShocks G A) hc
      obtain ⟨S, hSA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
      have hS : S ∈ shocks2 G := Finset.mem_powerset.mp hA hSA
      simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨e, f, he, hf, hef, _, rfl⟩
      have hsub : (afterShocks G A).edgeFinset ⊆ G.edgeFinset \ {e, f} := by
        intro x hx
        rw [SimpleGraph.mem_edgeFinset] at hx
        unfold afterShocks at hx
        rw [SimpleGraph.edgeSet_deleteEdges] at hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
        refine ⟨hx.1, ?_⟩
        intro hmem
        apply hx.2
        simp only [Finset.mem_coe, Finset.mem_biUnion, id_eq]
        exact ⟨{e, f}, hSA, hmem⟩
      have hpair_sub : ({e, f} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := by
        intro x hx
        rw [SimpleGraph.mem_edgeFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hm2 : 2 ≤ m := by
        have h2 := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hef, hcard] at h2
        exact h2
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, Finset.card_pair hef, hcard] at hle1
      omega
    simp [hnot]
  · intro hmem
    exact False.elim (hmem (Finset.empty_mem_powerset _))

private lemma um2r_small_iff_local {n m : ℕ} (hm : m ≤ n) (G : SimpleGraph (Fin n)) :
    UniformlyMost2Rel n m G ↔
      G ∈ ConnClass n m ∧ ∀ H ∈ ConnClass n m, numShocks2 G ≤ numShocks2 H := by
  unfold UniformlyMost2Rel UniformlyMostRel
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun H hH => ?_⟩
    have h12 : ((1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hle := hmax (1 / 2) h12 H hH
    rw [rel2_small_local hm H hH, rel2_small_local hm G hG] at hle
    by_contra hlt
    have hlt' : numShocks2 H < numShocks2 G := Nat.lt_of_not_ge hlt
    have hstrict : ((1 / 2 : ℝ)) ^ numShocks2 G < ((1 / 2 : ℝ)) ^ numShocks2 H :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt'
    linarith
  · rintro ⟨hG, hmin⟩
    refine ⟨hG, fun p hp H hH => ?_⟩
    rw [rel2_small_local hm H hH, rel2_small_local hm G hG]
    exact pow_le_pow_of_le_one (le_of_lt hp.1) (le_of_lt hp.2) (hmin H hH)

private lemma sym2_mem_and_ne {n : ℕ} {v u w v' u' w' : Fin n}
    (hu : v ≠ u) (_hw : v ≠ w) (huw : u ≠ w)
    (hu' : v' ≠ u') (hw' : v' ≠ w') (huw' : u' ≠ w')
    (heq : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin n))) = {s(v', u'), s(v', w')}) :
    v = v' ∧ ({u, w} : Finset (Fin n)) = {u', w'} := by
  have hv1 : s(v, u) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  have hv2 : s(v, w) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hv1 hv2
  rcases hv1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  rcases hv2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
  try (exfalso; first | exact hu h1 | exact hu h1.symm 
                      | exact hu' h1 | exact hu' h1.symm | exact hw' h1 | exact hw' h1.symm
                      | exact hu h2 | exact hu h2.symm 
                      | exact hu' h2 | exact hu' h2.symm | exact hw' h2 | exact hw' h2.symm
                      | exact huw h2 | exact huw h2.symm | exact huw' h2 | exact huw' h2.symm
                      | exact huw h1 | exact huw h1.symm | exact huw' h1 | exact huw' h1.symm
                      | exact huw (h1.symm.trans h2) | exact huw' (h1.symm.trans h2)
                      | exact hu (h1.trans h2.symm) )
  · exact ⟨rfl, by subst h2; rfl⟩
  · exact ⟨rfl, by subst h2; exact Finset.pair_comm _ _⟩

private lemma numShocks2_eq_sum_choose_local {n : ℕ} (G : SimpleGraph (Fin n)) :
    numShocks2 G = ∑ v : Fin n, (deg G v).choose 2 := by
  unfold numShocks2
  have hcard : ∀ v : Fin n, (deg G v).choose 2 = ((G.neighborFinset v).powersetCard 2).card := by
    intro v
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, deg_eq_degree]
  simp_rw [hcard]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (p : Σ _ : Fin n, Finset (Fin n)) _ =>
      p.snd.image (fun w => s(p.fst, w))) ?_ ?_ ?_
  · rintro ⟨v, s⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
    rcases Finset.card_eq_two.mp hp.2 with ⟨u, w, huw, rfl⟩
    have hu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hp.1 (by simp))
    have hw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (hp.1 (by simp))
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s(v, u), s(v, w), hu, hw, ?_, ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, ?_⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huw h2
      · exact hw.ne h1
    · simp [Finset.image_insert, Finset.image_singleton]
  · rintro ⟨v1, s1⟩ hp1 ⟨v2, s2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp1 hp2
    rcases Finset.card_eq_two.mp hp1.2 with ⟨u1, w1, huw1, rfl⟩
    rcases Finset.card_eq_two.mp hp2.2 with ⟨u2, w2, huw2, rfl⟩
    have hu1 : v1 ≠ u1 := ((SimpleGraph.mem_neighborFinset G v1 u1).mp (hp1.1 (by simp))).ne
    have hw1 : v1 ≠ w1 := ((SimpleGraph.mem_neighborFinset G v1 w1).mp (hp1.1 (by simp))).ne
    have hu2 : v2 ≠ u2 := ((SimpleGraph.mem_neighborFinset G v2 u2).mp (hp2.1 (by simp))).ne
    have hw2 : v2 ≠ w2 := ((SimpleGraph.mem_neighborFinset G v2 w2).mp (hp2.1 (by simp))).ne
    have heq' : ({s(v1, u1), s(v1, w1)} : Finset (Sym2 (Fin n))) = {s(v2, u2), s(v2, w2)} := by
      simpa [Finset.image_insert, Finset.image_singleton] using heq
    rcases sym2_mem_and_ne hu1 hw1 huw1 hu2 hw2 huw2 heq' with ⟨rfl, hs⟩
    simp [hs]
  · intro S hS
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have hu : G.Adj v u := he
    have hw : G.Adj v w := hf
    have huw : u ≠ w := fun h => hef (by rw [h])
    refine ⟨⟨v, {u, w}⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huw⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
    · simp [Finset.image_insert, Finset.image_singleton]

private lemma two_mul_choose_two_local : ∀ d : ℕ, 2 * d.choose 2 = d * (d - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih : 2 * (k + 1).choose 2 = (k + 1) * k := two_mul_choose_two_local (k + 1)
    have hrec : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 := Nat.choose_succ_succ (k + 1) 1
    rw [hrec, Nat.choose_one_right]
    change 2 * (k + 1 + (k + 1).choose 2) = (k + 2) * (k + 1)
    linarith

private lemma choose_two_int_identity (d : ℕ) :
    2 * ((d.choose 2 : ℕ) : ℤ) = 2 * (d : ℤ) - 2 + ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
  have h2 := two_mul_choose_two_local d
  cases d with
  | zero => simp
  | succ k =>
    have hk : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using h2
    have hkz : (2 : ℤ) * (((k + 1).choose 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast hk
    push_cast at hkz ⊢
    linarith

private lemma quad_one_two_nonneg (d : ℕ) : 0 ≤ ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
  rcases d with _ | _ | k
  · norm_num
  · norm_num
  · have hk : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    push_cast
    nlinarith

private lemma lemma_hand_local {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n m) :
    (2 * m - n : ℤ) ≤ numShocks2 G ∧
      ((numShocks2 G : ℤ) = 2 * m - n ↔ ∀ v, deg G v = 1 ∨ deg G v = 2) := by
  have hsum_deg : ∑ v : Fin n, deg G v = 2 * m := by
    simp_rw [deg_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges, ← edgeSet_ncard_eq, hG.2]
  have hsum_deg_z : ∑ v : Fin n, (deg G v : ℤ) = 2 * (m : ℤ) := by
    exact_mod_cast hsum_deg
  have hshock : 2 * (numShocks2 G : ℤ) =
      2 * (2 * (m : ℤ) - (n : ℤ)) + ∑ v : Fin n, ((deg G v : ℤ) - 1) * ((deg G v : ℤ) - 2) := by
    rw [numShocks2_eq_sum_choose_local]
    push_cast
    rw [Finset.mul_sum]
    simp_rw [choose_two_int_identity]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg_z]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_nonneg : 0 ≤ ∑ v : Fin n, ((deg G v : ℤ) - 1) * ((deg G v : ℤ) - 2) :=
    Finset.sum_nonneg fun v _ => quad_one_two_nonneg (deg G v)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq v
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 1) * ((deg G u : ℤ) - 2) = 0 := by linarith
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => quad_one_two_nonneg (deg G u))).mp
      hzero v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hv with h1 | h2
    · left; omega
    · right; omega
  · intro hall
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 1) * ((deg G u : ℤ) - 2) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rcases hall u with h | h <;> simp [h]
    linarith

private lemma exists_longest_path {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ (u w : Fin n) (p : G.Walk u w), p.IsPath ∧
      ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  let S : Finset ℕ := (Finset.range n).filter fun k =>
    ∃ (u w : Fin n) (p : G.Walk u w), p.IsPath ∧ p.length = k
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hn, ⟨0, hn⟩, ⟨0, hn⟩, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  let L := S.max' ⟨0, h0⟩
  have hLmem : L ∈ S := Finset.max'_mem S ⟨0, h0⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hLmem
  rcases hLmem.2 with ⟨u, w, p, hp, hlen⟩
  refine ⟨u, w, p, hp, fun a b q hq => ?_⟩
  have hq_lt : q.length < n := by
    have hcard := q.support.toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support,
        Fintype.card_fin] at hcard
    omega
  have hqS : q.length ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hq_lt, a, b, q, hq, rfl⟩
  rw [hlen]
  exact Finset.le_max' S q.length hqS

private lemma walk_support_adj_succ {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (p : G.Walk u w) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj p.support[i] p.support[i + 1] := by
  have hchain : p.support.IsChain G.Adj := p.isChain_adj_support
  exact List.isChain_iff_getElem.mp hchain i hi

private lemma walk_support_getElem_last {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (p : G.Walk u w) (i : ℕ) (hi : i + 1 = p.support.length) :
    p.support[i]'(by omega) = w := by
  have hlast := p.getLast_support
  rw [List.getLast_eq_getElem] at hlast
  have heq : i = p.support.length - 1 := by omega
  subst heq
  exact hlast

private lemma longest_path_max_ends {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (p : G.Walk u w) (hp : p.IsPath)
    (hmax : ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    (∀ x, G.Adj u x → x ∈ p.support) ∧ (∀ x, G.Adj w x → x ∈ p.support) := by
  constructor
  · intro x hux
    by_contra hx
    have hq : (SimpleGraph.Walk.cons hux.symm p).IsPath := hp.cons hx
    have hle := hmax x w _ hq
    simp at hle
  · intro x hwx
    by_contra hx
    have hprev : p.reverse.IsPath := hp.reverse
    have hxr : x ∉ p.reverse.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
    have hq : (SimpleGraph.Walk.cons hwx.symm p.reverse).IsPath := hprev.cons hxr
    have hle := hmax x u _ hq
    simp at hle

private lemma internal_neighborFinset_eq {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (p : G.Walk u w) (hp : p.IsPath) (hdeg2 : ∀ v, G.degree v ≤ 2)
    (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < p.support.length) :
    G.neighborFinset p.support[i] = {p.support[i - 1], p.support[i + 1]} := by
  have h1 : G.Adj p.support[i - 1] p.support[i] := by
    have := walk_support_adj_succ p (i - 1) (by omega)
    simpa [Nat.sub_add_cancel hi0] using this
  have h2 : G.Adj p.support[i] p.support[i + 1] := walk_support_adj_succ p i hi1
  have hne : p.support[i - 1] ≠ p.support[i + 1] := by
    intro heq
    have hinj := hp.support_nodup.getElem_inj_iff.mp heq
    omega
  have hsub : ({p.support[i - 1], p.support[i + 1]} : Finset (Fin n)) ⊆
      G.neighborFinset p.support[i] := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1.symm
    · exact h2
  have hcard_le : (G.neighborFinset p.support[i]).card ≤
      ({p.support[i - 1], p.support[i + 1]} : Finset (Fin n)).card := by
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg2 _
  exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm

private lemma walk_mem_closed {n : ℕ} {G : SimpleGraph (Fin n)} (S : Set (Fin n))
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) :
    ∀ {a b : Fin n} (_ : G.Walk a b), a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hadj q, ha => walk_mem_closed S hclosed q (hclosed _ _ ha hadj)

private lemma longest_path_spans {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (hconn : G.Connected) (hdeg2 : ∀ v, G.degree v ≤ 2)
    (p : G.Walk u w) (hp : p.IsPath)
    (hmax : ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    ∀ x : Fin n, x ∈ p.support := by
  have ⟨hstart, hend⟩ := longest_path_max_ends p hp hmax
  have hclosed : ∀ a b : Fin n, a ∈ p.support → G.Adj a b → b ∈ p.support := by
    intro a b ha hab
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : p.support[0] = u := by simp
      rw [h0] at hab
      exact hstart b hab
    · by_cases hiend : i + 1 = p.support.length
      · have hlast : p.support[i] = w := walk_support_getElem_last p i hiend
        rw [hlast] at hab
        exact hend b hab
      · have hnf := internal_neighborFinset_eq p hp hdeg2 i (by omega) (by omega)
        have hb : b ∈ G.neighborFinset p.support[i] :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hab
        rw [hnf] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> exact List.getElem_mem _
  intro x
  obtain ⟨q⟩ := hconn u x
  exact walk_mem_closed {y | y ∈ p.support} hclosed q p.start_mem_support

private lemma cycleGraph_deg_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    deg (SimpleGraph.cycleGraph n) v = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [deg_eq_degree]
  convert SimpleGraph.cycleGraph_degree_three_le

private lemma cycleGraph_in_connClass {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.cycleGraph n ∈ ConnClass n n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine ⟨SimpleGraph.cycleGraph_connected, ?_⟩
  rw [edgeSet_ncard_eq]
  have hsum := (SimpleGraph.cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : Fin (k + 3), (SimpleGraph.cycleGraph (k + 3)).degree v = 2 * (k + 3) := by
    simp [SimpleGraph.cycleGraph_degree_three_le, mul_comm]
  have hcard : (SimpleGraph.cycleGraph (k + 3)).edgeFinset.card = k + 3 := by omega
  convert hcard

theorem solution (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    UniformlyMost2Rel n n G ↔ Nonempty (G ≃g SimpleGraph.cycleGraph n) := by
  have hCconn : SimpleGraph.cycleGraph n ∈ ConnClass n n := cycleGraph_in_connClass hn
  have hCshocks : (numShocks2 (SimpleGraph.cycleGraph n) : ℤ) = 2 * (n : ℕ) - n :=
    (lemma_hand_local (SimpleGraph.cycleGraph n) hCconn).2.mpr
      (fun v => Or.inr (cycleGraph_deg_two hn v))
  rw [um2r_small_iff_local (le_refl n) G]
  constructor
  · rintro ⟨hGconn, hGmin⟩
    have hGle : numShocks2 G ≤ numShocks2 (SimpleGraph.cycleGraph n) := hGmin _ hCconn
    have hGge := (lemma_hand_local G hGconn).1
    have hGeq : (numShocks2 G : ℤ) = 2 * (n : ℕ) - n := by omega
    have hdeg12 : ∀ v, deg G v = 1 ∨ deg G v = 2 :=
      (lemma_hand_local G hGconn).2.mp hGeq
    have hdeg2 : ∀ v, G.degree v = 2 := by
      have hle2 : ∀ v, G.degree v ≤ 2 := by
        intro v; rw [← deg_eq_degree]; rcases hdeg12 v with h | h <;> omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [← edgeSet_ncard_eq, hGconn.2] at hsum
      by_contra hall
      have ⟨v0, hv0⟩ : ∃ v0, G.degree v0 ≠ 2 := by
        by_contra hno
        exact hall fun v => by by_contra hne; exact hno ⟨v, hne⟩
      have hv0_lt : G.degree v0 < 2 := by have := hle2 v0; omega
      have hsum_lt : ∑ v : Fin n, G.degree v < ∑ _ : Fin n, 2 :=
        Finset.sum_lt_sum (fun v _ => hle2 v) ⟨v0, Finset.mem_univ v0, hv0_lt⟩
      simp at hsum_lt
      omega
    have hdeg_le2 : ∀ v, G.degree v ≤ 2 := fun v => (hdeg2 v).le
    obtain ⟨u, w, p, hp, hmax⟩ := exists_longest_path (by omega) G
    have hspan := longest_path_spans hGconn.1 hdeg_le2 p hp hmax
    have hsupp_len : p.support.length = n := by
      have hto : p.support.toFinset = Finset.univ := by
        ext x; simp [hspan x]
      have hcard := congrArg Finset.card hto
      rw [List.toFinset_card_of_nodup hp.support_nodup, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have h0 : p.support[0]'(by omega) = u := by simp
    have hlast : p.support[n - 1]'(by omega) = w :=
      walk_support_getElem_last p (n - 1) (by omega)
    have hadj_uw : G.Adj u w := by
      have hdeg_u : (G.neighborFinset u).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 u]
      have h1 : p.support[1]'(by omega) ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        have := walk_support_adj_succ p 0 (by omega)
        simpa [h0] using this
      have hne_sub : (G.neighborFinset u \ {p.support[1]'(by omega)}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr h1),
            Finset.card_singleton, hdeg_u]
        omega
      obtain ⟨x, hx⟩ := hne_sub
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hspan x)
      have hj0 : j ≠ 0 := by
        intro h; subst h; exact hx.1.ne h0.symm
      have hj1 : j ≠ 1 := by
        intro h; subst h; exact hx.2 rfl
      by_cases hjend : j = n - 1
      · subst hjend
        simpa [hlast] using hx.1
      · have hnf := internal_neighborFinset_eq p hp hdeg_le2 j (by omega) (by omega)
        have hu_mem : u ∈ G.neighborFinset (p.support[j]'hj) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hx.1.symm
        rw [hnf] at hu_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h1' | h2'
        · have := hp.support_nodup.getElem_inj_iff.mp (h0.trans h1'); omega
        · have := hp.support_nodup.getElem_inj_iff.mp (h0.trans h2'); omega
    let f : Fin n → Fin n := fun i => p.support[i.val]'(by omega)
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (hp.support_nodup.getElem_inj_iff.mp hab)
    let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hfwd : ∀ a b : Fin n, (SimpleGraph.cycleGraph n).Adj a b → G.Adj (e a) (e b) := by
      intro a b hab
      rw [SimpleGraph.cycleGraph_adj'] at hab
      rcases hab with h1 | h2
      · by_cases hlt : b < a
        · have hsub : a.val - b.val = 1 := by
            rw [Fin.coe_sub_iff_le.mpr (le_of_lt hlt)] at h1; exact h1
          have := walk_support_adj_succ p b.val (by omega)
          simpa [e, f, show b.val + 1 = a.val by omega] using this.symm
        · have hne : a ≠ b := by
            intro heq; subst heq; rw [Fin.coe_sub_iff_le.mpr (le_refl a)] at h1; omega
          have hlt' : a < b := lt_of_le_of_ne (not_lt.mp hlt) hne
          have hwrap := Fin.coe_sub_iff_lt.mpr hlt'
          have ha0 : a.val = 0 := by omega
          have hb1 : b.val = n - 1 := by omega
          simpa [e, f, ha0, hb1, h0, hlast] using hadj_uw
      · by_cases hlt : a < b
        · have hsub : b.val - a.val = 1 := by
            rw [Fin.coe_sub_iff_le.mpr (le_of_lt hlt)] at h2; exact h2
          have := walk_support_adj_succ p a.val (by omega)
          simpa [e, f, show a.val + 1 = b.val by omega] using this
        · have hne : b ≠ a := by
            intro heq; subst heq; rw [Fin.coe_sub_iff_le.mpr (le_refl b)] at h2; omega
          have hlt' : b < a := lt_of_le_of_ne (not_lt.mp hlt) hne
          have hwrap := Fin.coe_sub_iff_lt.mpr hlt'
          have hb0 : b.val = 0 := by omega
          have ha1 : a.val = n - 1 := by omega
          simpa [e, f, hb0, ha1, h0, hlast] using hadj_uw.symm
    have hmap : ∀ {a b : Fin n}, G.Adj (e a) (e b) ↔ (SimpleGraph.cycleGraph n).Adj a b := by
      intro a b
      constructor
      · intro hab
        have hsub : ((SimpleGraph.cycleGraph n).neighborFinset a).image e ⊆
            G.neighborFinset (e a) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          exact hfwd a x hx
        have hcard_eq : (G.neighborFinset (e a)).card ≤
            (((SimpleGraph.cycleGraph n).neighborFinset a).image e).card := by
          rw [Finset.card_image_of_injective _ e.injective,
              SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree, hdeg2 (e a)]
          have hcd : (SimpleGraph.cycleGraph n).degree a = 2 := by
            have := cycleGraph_deg_two hn a
            rw [deg_eq_degree] at this
            convert this
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq
        have hmem : e b ∈ G.neighborFinset (e a) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hab
        rw [← heq, Finset.mem_image] at hmem
        rcases hmem with ⟨x, hx, hxe⟩
        have hxb : x = b := e.injective hxe
        subst hxb
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      · exact hfwd a b
    exact ⟨(RelIso.mk e hmap).symm⟩
  · rintro ⟨iso⟩
    have hGconn : G ∈ ConnClass n n := by
      refine ⟨iso.symm.connected_iff.mp hCconn.1, ?_⟩
      rw [edgeSet_ncard_eq, iso.card_edgeFinset_eq]
      have hCcard := hCconn.2
      rw [edgeSet_ncard_eq] at hCcard
      convert hCcard
    have hGdeg : ∀ v, deg G v = 1 ∨ deg G v = 2 := by
      intro v
      right
      rw [deg_eq_degree, ← iso.degree_eq v]
      have := cycleGraph_deg_two hn (iso v)
      rw [deg_eq_degree] at this
      convert this
    have hGshocks : (numShocks2 G : ℤ) = 2 * (n : ℕ) - n :=
      (lemma_hand_local G hGconn).2.mpr hGdeg
    refine ⟨hGconn, fun H hH => ?_⟩
    have hHge := (lemma_hand_local H hH).1
    omega
