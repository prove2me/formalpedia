-- Prove2me | solution 1 for PivotADO.OneHop.claim_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:57.940422+00:00
-- url     : https://prove2.me/submissions/1ef17bf5-e694-40e2-b22b-f3ba67cb924c

import Definitions.hex_58.hex_a7.Def_PivotADO_OneHop_Charging
import Theorems.hex_eb.hex_55.Thm_PivotADO_OneHop_lemma_6

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolC11

open SimpleGraph

lemma edist_getVert {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : (p.length : ℕ∞) = G.edist u v) (i : ℕ) (hi : i ≤ p.length) :
    G.edist u (p.getVert i) = (i : ℕ∞) ∧
      G.edist (p.getVert i) v = ((p.length - i : ℕ) : ℕ∞) := by
  have h1 : G.edist u (p.getVert i) ≤ (i : ℕ∞) := by
    have := SimpleGraph.edist_le (p.take i)
    rw [Walk.take_length, min_eq_left hi] at this
    exact this
  have h2 : G.edist (p.getVert i) v ≤ ((p.length - i : ℕ) : ℕ∞) := by
    have := SimpleGraph.edist_le (p.drop i)
    rwa [Walk.drop_length] at this
  have h3 : G.edist u v ≤ G.edist u (p.getVert i) + G.edist (p.getVert i) v :=
    SimpleGraph.edist_triangle
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top i) h1)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (p.length - i)) h2)
  rw [← ha] at h1 h3 ⊢
  rw [← hb] at h2 h3 ⊢
  rw [← hp] at h3
  have h1' : a ≤ i := by exact_mod_cast h1
  have h2' : b ≤ p.length - i := by exact_mod_cast h2
  have h3' : p.length ≤ a + b := by exact_mod_cast h3
  constructor
  · congr 1; omega
  · congr 1; omega

lemma getVert_eq_of_take {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk u w) (t : ℕ) (hp : t ≤ p.length) (hq : t ≤ q.length)
    (h : p.support.take (t + 1) = q.support.take (t + 1)) : p.getVert t = q.getVert t := by
  have h' := congrArg (fun l : List V => l[t]?) h
  simp only [List.getElem?_take, show t < t + 1 by omega, if_true] at h'
  rw [← Walk.getVert_eq_support_getElem? p hp, ← Walk.getVert_eq_support_getElem? q hq] at h'
  exact Option.some_injective _ h'

lemma not_aligned_self {V : Type*} {G : SimpleGraph V} (P : PathSystem G) (t : ℕ)
    (ht : 1 ≤ t) (u v : V) : ¬ Aligned P t u v u := by
  rintro ⟨hp, hv, htp, -, -⟩
  have := P.shortest u u hp
  rw [SimpleGraph.edist_self] at this
  have h0 : (P.path u u hp).length = 0 := by exact_mod_cast this
  omega

lemma card_sphere_pairs {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℕ) :
    (Finset.univ.filter (fun x : V × V => G.edist x.1 x.2 = (c : ℕ∞))).card =
      ∑ u : V, (Finset.univ.filter (fun v : V => G.edist u v = (c : ℕ∞))).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.card_filter]

lemma natCard_subtype_eq {V : Type*} [Fintype V] (Q : V → Prop) :
    Nat.card {v : V // Q v} = (Finset.univ.filter Q).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end PivotADO.OneHop.SolC11

open PivotADO.OneHop PivotADO.OneHop.SolC11 SimpleGraph

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g r : ℕ) (k : ℝ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (hd3 : 3 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) (P : PathSystem G)
    (hlarge : 2 * alignmentDepth d r + 1 ≤ pairDistance g k) :
    let c := pairDistance g k
    let t := alignmentDepth d r
    Fintype.card V * d * (d - 1) ^ (c - 1) ≤ 4 * Nat.card (nonAlignedPairs O P c t) := by
  intro c t
  have hct : 2 * t + 1 ≤ c := hlarge
  have ht1 : 1 ≤ t := by show 1 ≤ 1 + Nat.clog (d - 1) (4 * r); omega
  have h4r : 4 * r ≤ (d - 1) ^ (t - 1) := by
    have : t - 1 = Nat.clog (d - 1) (4 * r) := by
      show 1 + Nat.clog (d - 1) (4 * r) - 1 = _; omega
    rw [this]
    exact Nat.le_pow_clog (by omega) _
  have hctree : c ≤ treeRadius g := by
    show ⌊(g : ℝ) / (k + 1)⌋₊ - 1 ≤ g / 2 - 1
    have h1 : ⌊(g : ℝ) / (k + 1)⌋₊ ≤ ⌊(g : ℝ) / 2⌋₊ := by
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h2 : ⌊(g : ℝ) / 2⌋₊ = g / 2 := by
      have := Nat.floor_div_eq_div (K := ℝ) g 2
      simpa using this
    omega
  have L6 := lemma_6 G d g hd hg P
  -- sphere count
  set S : Finset (V × V) := Finset.univ.filter (fun x : V × V => G.edist x.1 x.2 = (c : ℕ∞))
    with hS
  have hScard : S.card = Fintype.card V * (d * (d - 1) ^ (c - 1)) := by
    rw [hS, card_sphere_pairs]
    have : ∀ u : V, (Finset.univ.filter (fun v : V => G.edist u v = (c : ℕ∞))).card =
        d * (d - 1) ^ (c - 1) := by
      intro u
      have := (L6.1 u c hctree).2.2 (by omega)
      rw [natCard_subtype_eq] at this
      convert this
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- aligned count for a single pivot
  have hal : ∀ u pu : V,
      (Finset.univ.filter (fun v : V => G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu)).card ≤
        (d - 1) ^ (c - t) := by
    intro u pu
    by_cases hex : ∃ v, G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu
    swap
    · push Not at hex
      have : (Finset.univ.filter (fun v : V => G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu))
          = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        exact hex v
      rw [this]; simp
    obtain ⟨v0, -, hp, -, htp, -, -⟩ := hex
    set w := (P.path u pu hp).getVert t with hw
    have hwd : G.edist u w = (t : ℕ∞) :=
      (edist_getVert (P.path u pu hp) (P.shortest u pu hp) t htp).1
    have hwu : w ≠ u := by
      intro h
      rw [h, SimpleGraph.edist_self] at hwd
      have : (t : ℕ∞) = 0 := hwd.symm
      have : t = 0 := by exact_mod_cast this
      omega
    have hcond : G.edist u w + ((c - t : ℕ) : ℕ∞) ≤ (treeRadius g : ℕ∞) := by
      rw [hwd]
      have : t + (c - t) ≤ treeRadius g := by omega
      exact_mod_cast this
    have hcard := L6.2 w u (c - t) hwu hcond
    rw [natCard_subtype_eq] at hcard
    rw [← hcard]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨hvc, hp', hv', htp', htv', htake⟩ := hv
    have hlen : (P.path u v hv').length = c := by
      have := P.shortest u v hv'
      rw [hvc] at this
      exact_mod_cast this
    have hgv : (P.path u pu hp').getVert t = (P.path u v hv').getVert t :=
      getVert_eq_of_take _ _ t htp' htv' htake
    have hwv : w = (P.path u v hv').getVert t := hgv
    refine ⟨?_, hv', ?_⟩
    · rw [hwv]
      have := (edist_getVert (P.path u v hv') (P.shortest u v hv') t htv').2
      rw [this, hlen]
    · rw [hwv]; exact Walk.getVert_mem_support _ _
  -- bad sets
  set B1 : Finset (V × V) := S.filter (fun x => ∃ pu ∈ O.pivots x.1, Aligned P t x.1 x.2 pu)
    with hB1
  set B2 : Finset (V × V) := S.filter (fun x => ∃ pv ∈ O.pivots x.2, Aligned P t x.2 x.1 pv)
    with hB2
  have hB1card : B1.card ≤ Fintype.card V * ((r - 1) * (d - 1) ^ (c - t)) := by
    have hsub : B1 ⊆ Finset.univ.biUnion (fun u : V => ((O.pivots u).erase u).biUnion
        (fun pu => (Finset.univ.filter
          (fun v : V => G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu)).image
            (fun v => (u, v)))) := by
      intro x hx
      simp only [hB1, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hxc, pu, hpu, hal'⟩ := hx
      have hne : pu ≠ x.1 := by
        rintro rfl; exact not_aligned_self P t ht1 _ _ hal'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_image, Finset.mem_filter]
      exact ⟨x.1, pu, ⟨hne, hpu⟩, x.2, ⟨hxc, hal'⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    have : ∀ u ∈ (Finset.univ : Finset V),
        (((O.pivots u).erase u).biUnion (fun pu => (Finset.univ.filter
          (fun v : V => G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu)).image
            (fun v => (u, v)))).card ≤ (r - 1) * (d - 1) ^ (c - t) := by
      intro u _
      refine (Finset.card_biUnion_le).trans ?_
      have h1 : ∀ pu ∈ (O.pivots u).erase u, ((Finset.univ.filter
          (fun v : V => G.edist u v = (c : ℕ∞) ∧ Aligned P t u v pu)).image
            (fun v => (u, v))).card ≤ (d - 1) ^ (c - t) :=
        fun pu _ => Finset.card_image_le.trans (hal u pu)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      rw [Finset.card_erase_of_mem (O.self_mem u)]
      have := O.card_le u
      omega
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hB2card : B2.card ≤ B1.card := by
    have hsub : B2 ⊆ B1.image Prod.swap := by
      intro x hx
      simp only [hB2, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hxc, pv, hpv, hal'⟩ := hx
      refine Finset.mem_image.mpr ⟨x.swap, ?_, Prod.swap_swap x⟩
      simp only [hB1, hS, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap]
      exact ⟨by rw [SimpleGraph.edist_comm]; exact hxc, pv, hpv, hal'⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- good set
  set Good : Finset (V × V) := (S \ B1) \ B2 with hGood
  have hS_le : S.card ≤ Good.card + B1.card + B2.card := by
    have h1 : S.card ≤ (S \ B1).card + B1.card := Finset.card_le_card_sdiff_add_card
    have h2 : (S \ B1).card ≤ Good.card + B2.card := Finset.card_le_card_sdiff_add_card
    omega
  have hGood_na : ∀ x ∈ Good, NonAligned O P c t x.1 x.2 := by
    intro x hx
    simp only [hGood, hB1, hB2, hS, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    obtain ⟨⟨hxc, hn1⟩, hn2⟩ := hx
    refine ⟨?_, hxc, ?_, ?_⟩
    · intro h
      rw [h, SimpleGraph.edist_self] at hxc
      have : (c : ℕ∞) = 0 := hxc.symm
      have : c = 0 := by exact_mod_cast this
      omega
    · intro pu hpu hal'
      exact hn1 ⟨hxc, pu, hpu, hal'⟩
    · intro pv hpv hal'
      exact hn2 ⟨hxc, pv, hpv, hal'⟩
  have hGood_card : Good.card ≤ 2 * (Good.image (fun x : V × V => s(x.1, x.2))).card := by
    apply Finset.card_le_mul_card_image
    intro b hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    have hsub : Good.filter (fun x : V × V => s(x.1, x.2) = s(y.1, y.2)) ⊆ {y, y.swap} := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have := hx.2
      have h' : s(x.1, x.2) = s(y.1, y.2) := this
      rcases Sym2.mk_eq_mk_iff.mp h' with h | h
      · simp [h]
      · simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have himage : (Good.image (fun x : V × V => s(x.1, x.2))).card ≤
      Nat.card (nonAlignedPairs O P c t) := by
    rw [Nat.card_eq_card_toFinset]
    refine Finset.card_le_card (fun e he => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [Set.mem_toFinset]
    exact ⟨x.1, x.2, rfl, hGood_na x hx⟩
  -- arithmetic
  have h4X : 4 * ((r - 1) * (d - 1) ^ (c - t)) ≤ d * (d - 1) ^ (c - 1) := by
    have hsplit : (d - 1) ^ (c - 1) = (d - 1) ^ (t - 1) * (d - 1) ^ (c - t) := by
      rw [← pow_add]; congr 1; omega
    calc 4 * ((r - 1) * (d - 1) ^ (c - t)) = (4 * (r - 1)) * (d - 1) ^ (c - t) := by ring
      _ ≤ (d - 1) ^ (t - 1) * (d - 1) ^ (c - t) :=
          Nat.mul_le_mul_right _ (le_trans (by omega) h4r)
      _ = (d - 1) ^ (c - 1) := hsplit.symm
      _ ≤ d * (d - 1) ^ (c - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hnX : 4 * (Fintype.card V * ((r - 1) * (d - 1) ^ (c - t))) ≤
      Fintype.card V * (d * (d - 1) ^ (c - 1)) := by
    calc 4 * (Fintype.card V * ((r - 1) * (d - 1) ^ (c - t)))
        = Fintype.card V * (4 * ((r - 1) * (d - 1) ^ (c - t))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4X
  have hM := hGood_card.trans (Nat.mul_le_mul_left 2 himage)
  have e1 : Fintype.card V * d * (d - 1) ^ (c - 1) = Fintype.card V * (d * (d - 1) ^ (c - 1)) := by
    ring
  rw [e1]
  generalize Fintype.card V * (d * (d - 1) ^ (c - 1)) = A at *
  generalize Fintype.card V * ((r - 1) * (d - 1) ^ (c - t)) = X at *
  omega
