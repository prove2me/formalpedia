-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.grid_of_grill
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:34.811241+00:00
-- url     : https://prove2.me/submissions/3ecc99ac-1b36-4d7d-acf8-1d5fff27ef1c

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace ExGrid_grid_of_grill_aux

open Classical

def Good {α : Type} (H : SimpleGraph α) (r : ℕ) (x : Fin r → α) : Prop :=
  Function.Injective x ∧ ∀ (j : ℕ) (hj : j + 1 < r),
    ∃ p : H.Walk (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩),
      p.IsPath ∧ ∀ v ∈ p.support, ∀ l : Fin r, v = x l → l.val = j ∨ l.val = j + 1

lemma last_step {α : Type} {H : SimpleGraph α} {u v : α} (p : H.Walk u v) (hp : 0 < p.length) :
    ∃ w, ∃ q : H.Walk u w, ∃ h : H.Adj w v, p = q.concat h := by
  induction p with
  | nil => simp at hp
  | @cons a b c h p ih =>
    by_cases h0 : p.length = 0
    · have := SimpleGraph.Walk.eq_of_length_eq_zero h0
      subst this
      cases p with
      | nil => exact ⟨a, SimpleGraph.Walk.nil, h, rfl⟩
      | cons _ _ => simp at h0
    · obtain ⟨w, q, hw, hq⟩ := ih (by omega)
      exact ⟨w, SimpleGraph.Walk.cons h q, hw, by subst hq; rfl⟩

lemma conn_of_walks {α : Type} {G : SimpleGraph α} (S : Set α) (z0 : α) (hz0 : z0 ∈ S)
    (h : ∀ z ∈ S, ∃ p : G.Walk z0 z, ∀ w ∈ p.support, w ∈ S) : (G.induce S).Connected := by
  refine G.induce_connected_of_patches z0 hz0 ?_
  intro v hv
  obtain ⟨p, hp⟩ := h v hv
  refine ⟨{w | w ∈ p.support}, fun w hw => hp w hw, p.start_mem_support, p.end_mem_support, ?_⟩
  exact (p.connected_induce_support).preconnected _ _

lemma ball_card {α : Type} [Fintype α] (H : SimpleGraph α) (r : ℕ)
    (hdeg : ∀ c, (H.neighborFinset c).card < r) (x0 : α) :
    ∀ t : ℕ, (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ t)).card ≤ r ^ t := by
  intro t
  induction t with
  | zero =>
    have : (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ 0)) ⊆ {x0} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero] at hv
      obtain ⟨p, hp⟩ := hv
      have := SimpleGraph.Walk.eq_of_length_eq_zero hp
      simp [this]
    simpa using Finset.card_le_card this
  | succ t ih =>
    have hsub : (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ t + 1)) ⊆
        (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ t)).biUnion
          (fun u => insert u (H.neighborFinset u)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := hv
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      by_cases hle : p.length ≤ t
      · exact ⟨v, ⟨p, hle⟩, Or.inl rfl⟩
      · obtain ⟨w, q, hw, hq⟩ := last_step p (by omega)
        subst hq
        rw [SimpleGraph.Walk.length_concat] at hp
        exact ⟨w, ⟨q, by omega⟩, Or.inr hw⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ t)),
            (insert u (H.neighborFinset u)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ t)), r := by
          apply Finset.sum_le_sum
          intro u _
          have := Finset.card_insert_le u (H.neighborFinset u)
          have := hdeg u
          omega
      _ = _ * r := by simp
      _ ≤ r ^ t * r := Nat.mul_le_mul_right _ ih
      _ = r ^ (t + 1) := by ring

lemma good_exists {α : Type} [Fintype α] (H : SimpleGraph α) (hc : H.Connected) (r : ℕ)
    (hr : 2 ≤ r) (hN : r ^ r + 1 ≤ Fintype.card α) : ∃ x : Fin r → α, Good H r x := by
  by_cases hdeg : ∃ c, r ≤ (H.neighborFinset c).card
  · obtain ⟨c, hc⟩ := hdeg
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hc
    let e := t.equivFin.symm
    let x : Fin r → α := fun i => (e (Fin.cast htc.symm i)).1
    have hxinj : Function.Injective x := by
      intro i j hij
      have := Subtype.val_injective hij
      have := e.injective this
      exact Fin.cast_injective _ this
    have hxadj : ∀ i, H.Adj c (x i) := by
      intro i
      have : x i ∈ t := (e (Fin.cast htc.symm i)).2
      exact (SimpleGraph.mem_neighborFinset _ _ _).1 (ht this)
    refine ⟨x, hxinj, ?_⟩
    intro j hj
    refine ⟨SimpleGraph.Walk.cons (hxadj _).symm
      (SimpleGraph.Walk.cons (hxadj _) SimpleGraph.Walk.nil), ?_, ?_⟩
    · have h1 := (hxadj ⟨j, by omega⟩).ne
      have h2 := (hxadj ⟨j+1, hj⟩).ne
      have h3 : x ⟨j, by omega⟩ ≠ x ⟨j+1, hj⟩ := by
        intro h; have := hxinj h; simp [Fin.ext_iff] at this
      simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_nil, SimpleGraph.Walk.nil_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, true_and]
      refine ⟨fun h => h2 h, ?_⟩
      push Not
      exact ⟨fun h => h1 h.symm, h3⟩
    · intro v hv l hl
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv
      · subst hv; have := hxinj hl; left; rw [← this]
      · subst hv; exact absurd hl (hxadj l).ne
      · subst hv; have := hxinj hl; right; rw [← this]
  · push Not at hdeg
    have hne : Nonempty α := by
      rw [← Fintype.card_pos_iff]; omega
    obtain ⟨x0⟩ := hne
    have hb := ball_card H r hdeg x0 (r - 2)
    have hlt : r ^ (r - 2) < Fintype.card α := by
      have : r ^ (r - 2) ≤ r ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have : ∃ v, v ∉ (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ r - 2)) := by
      by_contra hcon
      push Not at hcon
      have : (Finset.univ.filter (fun v => ∃ p : H.Walk x0 v, p.length ≤ r - 2)) = Finset.univ :=
        Finset.eq_univ_of_forall hcon
      rw [this, Finset.card_univ] at hb
      omega
    obtain ⟨v, hv⟩ := this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hv
    obtain ⟨w⟩ := hc.preconnected x0 v
    let p := w.bypass
    have hp : p.IsPath := w.bypass_isPath
    have hlen : r - 1 ≤ p.length := by have := hv p; omega
    let x : Fin r → α := fun i => p.getVert i.val
    have hxinj : Function.Injective x := by
      intro i j hij
      have := hp.getVert_injOn (show i.val ∈ {i | i ≤ p.length} by simp; omega)
        (show j.val ∈ {i | i ≤ p.length} by simp; omega) hij
      exact Fin.ext this
    refine ⟨x, hxinj, ?_⟩
    intro j hj
    have hadj : H.Adj (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩) := p.adj_getVert_succ (i := j) (by omega)
    refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_nil, SimpleGraph.Walk.nil_nil,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
      exact hadj.ne
    · intro u hu l hl
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu
      · subst hu; have := hxinj hl; left; rw [← this]
      · subst hu; have := hxinj hl; right; rw [← this]


open RobertsonSeymour1986.GM5

lemma row_walk {N D : ℕ} (Γ : SimpleGraph (Fin N × Fin D))
    (hrow : ∀ (s : Fin N) (n n' : Fin D), n.val + 1 = n'.val → Γ.Adj (s, n) (s, n'))
    (s : Fin N) (a : Fin D) : ∀ (len : ℕ) (h : a.val + len < D),
    ∃ p : Γ.Walk (s, a) (s, ⟨a.val + len, h⟩),
      ∀ w ∈ p.support, w.1 = s ∧ a.val ≤ w.2.val ∧ w.2.val ≤ a.val + len := by
  intro len
  induction len with
  | zero =>
    intro h
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; simp
  | succ len ih =>
    intro h
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : Γ.Adj (s, (⟨a.val + len, by omega⟩ : Fin D)) (s, ⟨a.val + (len + 1), h⟩) :=
      hrow s _ _ (by simp; omega)
    refine ⟨p.concat hadj, ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hw
    rcases hw with hw | hw
    · have := hp w hw; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; simp

lemma row_walk' {N D : ℕ} (Γ : SimpleGraph (Fin N × Fin D))
    (hrow : ∀ (s : Fin N) (n n' : Fin D), n.val + 1 = n'.val → Γ.Adj (s, n) (s, n'))
    (s : Fin N) (a b : Fin D) (hab : a.val ≤ b.val) :
    ∃ p : Γ.Walk (s, a) (s, b), ∀ w ∈ p.support, w.1 = s ∧ a.val ≤ w.2.val ∧ w.2.val ≤ b.val := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨len, rfl⟩ : ∃ len, b = a.val + len := ⟨b - a.val, by simp at hab; omega⟩
  exact row_walk Γ hrow s a len hb

lemma grid_adj_cases {r : ℕ} {a b : Fin r × Fin r} (h : (grid r).Adj a b) :
    (a.1.val + 1 = b.1.val ∧ a.2 = b.2) ∨ (b.1.val + 1 = a.1.val ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.1 = b.1 ∧ b.2.val + 1 = a.2.val) := by
  have h' : |((a.1 : ℕ) : ℤ) - ((b.1 : ℕ) : ℤ)| + |((a.2 : ℕ) : ℤ) - ((b.2 : ℕ) : ℤ)| = 1 := h
  rw [Fin.ext_iff, Fin.ext_iff]
  rcases abs_cases (((a.1 : ℕ) : ℤ) - ((b.1 : ℕ) : ℤ)) with h1 | h1 <;>
  rcases abs_cases (((a.2 : ℕ) : ℤ) - ((b.2 : ℕ) : ℤ)) with h2 | h2 <;> omega

lemma grid_model {N D r : ℕ} (hr : 1 ≤ r) (Γ : SimpleGraph (Fin N × Fin D))
    (hrow : ∀ (s : Fin N) (n n' : Fin D), n.val + 1 = n'.val → Γ.Adj (s, n) (s, n'))
    (x : Fin r → Fin N) (hx : Function.Injective x) (idx : Fin (r * r) → Fin D)
    (hidx : StrictMono idx)
    (hgood : ∀ m, Good (Γ.comap (fun s : Fin N => (s, idx m))) r x) : IsMinor (grid r) Γ := by
  let ι : ℕ → ℕ := fun m => if h : m < r * r then (idx ⟨m, h⟩).val else D
  have hιD : ∀ m, m < r * r → ι m < D := by
    intro m hm; simp only [ι, dif_pos hm]; exact (idx _).isLt
  have hmono : ∀ m m', m < m' → m' ≤ r * r → ι m < ι m' := by
    intro m m' hlt hle
    have hm : m < r * r := by omega
    by_cases hm' : m' < r * r
    · simp only [ι, dif_pos hm, dif_pos hm']
      exact hidx (show (⟨m, hm⟩ : Fin (r * r)) < ⟨m', hm'⟩ from hlt)
    · simp only [ι, dif_pos hm, dif_neg hm']; exact (idx _).isLt
  have hmono' : ∀ m m', m ≤ m' → m' ≤ r * r → ι m ≤ ι m' := by
    intro m m' hle hle'
    rcases Nat.eq_or_lt_of_le hle with h | h
    · subst h; rfl
    · exact (hmono m m' h hle').le
  have hkr : ∀ k : Fin r, k.val * r + r ≤ r * r := by
    intro k; have := Nat.mul_le_mul_right r (show k.val + 1 ≤ r from k.isLt)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hjk : ∀ j k : Fin r, k.val * r + j.val < r * r := by
    intro j k; have := hkr k; have := j.isLt; omega
  let cfin : Fin r → Fin r → Fin D := fun j k => idx ⟨k.val * r + j.val, hjk j k⟩
  have hcfin : ∀ j k, (cfin j k).val = ι (k.val * r + j.val) := by
    intro j k; simp only [cfin, ι, dif_pos (hjk j k)]
  -- block facts
  have hcblk : ∀ j k : Fin r, ι (k.val * r) ≤ (cfin j k).val ∧
      (cfin j k).val < ι ((k.val + 1) * r) := by
    intro j k
    rw [hcfin]
    refine ⟨hmono' _ _ (by omega) (by have := hjk j k; omega), hmono _ _ ?_ ?_⟩
    · rw [Nat.add_mul, one_mul]; have := j.isLt; omega
    · rw [Nat.add_mul, one_mul]; exact hkr k
  have hblk : ∀ (k k' : Fin r) (n : ℕ), ι (k.val * r) ≤ n → n < ι ((k.val + 1) * r) →
      ι (k'.val * r) ≤ n → n < ι ((k'.val + 1) * r) → k = k' := by
    intro k k' n h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hmono' ((k.val + 1) * r) (k'.val * r)
        (Nat.mul_le_mul_right r hlt) (by have := hkr k'; omega)
      omega
    · have := hmono' ((k'.val + 1) * r) (k.val * r)
        (Nat.mul_le_mul_right r hlt) (by have := hkr k; omega)
      omega
  -- paths
  have hQ : ∀ (j k : Fin r) (hj : j.val + 1 < r), ∃ w : Fin N,
      ∃ q : (Γ.comap (fun s : Fin N => (s, cfin j k))).Walk (x j) w,
        Γ.Adj (w, cfin j k) (x ⟨j.val + 1, hj⟩, cfin j k) ∧
        ∀ v ∈ q.support, ∀ l, v = x l → l = j := by
    intro j k hj
    obtain ⟨_, hpath⟩ := hgood ⟨k.val * r + j.val, hjk j k⟩
    obtain ⟨p, hp, hav⟩ := hpath j.val hj
    have hne : x j ≠ x ⟨j.val + 1, hj⟩ := by
      intro h; have := hx h; simp [Fin.ext_iff] at this
    have hpos : 0 < p.length := by
      by_contra h0
      have := SimpleGraph.Walk.eq_of_length_eq_zero (show p.length = 0 by omega)
      exact hne this
    obtain ⟨w, q, hw, hq⟩ := last_step p hpos
    refine ⟨w, q, hw, ?_⟩
    intro v hv l hl
    have hsupp : p.support = q.support ++ [x ⟨j.val + 1, hj⟩] := by
      rw [hq, SimpleGraph.Walk.support_concat]
    have hvp : v ∈ p.support := by rw [hsupp]; exact List.mem_append_left _ hv
    rcases hav v hvp l hl with h | h
    · exact Fin.ext h
    · exfalso
      have hnd := hp.support_nodup
      rw [hsupp, List.nodup_append] at hnd
      have hl' : l = ⟨j.val + 1, hj⟩ := Fin.ext h
      subst hl'
      exact hnd.2.2 v hv _ (List.mem_singleton.2 rfl) (by rw [hl])
  choose W Q hQadj hQav using hQ
  let rowS : Fin r × Fin r → Set (Fin N × Fin D) := fun a =>
    {z | z.1 = x a.1 ∧ ι (a.2.val * r) ≤ z.2.val ∧ z.2.val < ι ((a.2.val + 1) * r)}
  let colS : Fin r × Fin r → Set (Fin N × Fin D) := fun a =>
    {z | ∃ hj : a.1.val + 1 < r, z.2 = cfin a.1 a.2 ∧ z.1 ∈ (Q a.1 a.2 hj).support}
  let β : Fin r × Fin r → Set (Fin N × Fin D) := fun a => rowS a ∪ colS a
  have hlo : ∀ k : Fin r, ι (k.val * r) < D := fun k => hιD _ (by have := hkr k; omega)
  have hloblk : ∀ k : Fin r, ι (k.val * r) < ι ((k.val + 1) * r) := by
    intro k; apply hmono
    · rw [Nat.add_mul, one_mul]; omega
    · rw [Nat.add_mul, one_mul]; exact hkr k
  refine ⟨β, ?_, ?_, ?_⟩
  · -- nonempty and connected
    intro a
    let z0 : Fin N × Fin D := (x a.1, ⟨ι (a.2.val * r), hlo a.2⟩)
    have hz0 : z0 ∈ β a := Or.inl ⟨rfl, le_refl _, hloblk a.2⟩
    refine ⟨⟨z0, hz0⟩, conn_of_walks (β a) z0 hz0 ?_⟩
    intro z hz
    rcases hz with ⟨hz1, hz2, hz3⟩ | ⟨hj, hz2, hz3⟩
    · obtain ⟨z1, z2⟩ := z
      simp only at hz1 hz2 hz3
      subst hz1
      obtain ⟨p, hp⟩ := row_walk' Γ hrow (x a.1) ⟨ι (a.2.val * r), hlo a.2⟩ z2 hz2
      refine ⟨p, fun w hw => Or.inl ?_⟩
      obtain ⟨h1, h2, h3⟩ := hp w hw
      exact ⟨h1, h2, by omega⟩
    · obtain ⟨z1, z2⟩ := z
      simp only at hz2 hz3
      subst hz2
      obtain ⟨p, hp⟩ := row_walk' Γ hrow (x a.1) ⟨ι (a.2.val * r), hlo a.2⟩ (cfin a.1 a.2)
        (hcblk a.1 a.2).1
      let φ : (Γ.comap (fun s : Fin N => (s, cfin a.1 a.2))) →g Γ :=
        ⟨fun s => (s, cfin a.1 a.2), fun h => h⟩
      let q := ((Q a.1 a.2 hj).takeUntil z1 hz3).map φ
      refine ⟨p.append q, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · left
        obtain ⟨h1, h2, h3⟩ := hp w hw
        exact ⟨h1, h2, by have := (hcblk a.1 a.2).2; omega⟩
      · right
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        exact ⟨hj, rfl, SimpleGraph.Walk.support_takeUntil_subset _ _ hu⟩
  · -- disjoint
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    apply hab
    have rowrow : ∀ a b, z ∈ rowS a → z ∈ rowS b → a = b := by
      intro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
      have h1 : a.1 = b.1 := hx (ha1.symm.trans hb1)
      have h2 : a.2 = b.2 := hblk a.2 b.2 _ ha2 ha3 hb2 hb3
      exact Prod.ext h1 h2
    have colblk : ∀ a, z ∈ colS a → ι (a.2.val * r) ≤ z.2.val ∧ z.2.val < ι ((a.2.val + 1) * r) := by
      intro a ⟨hj, h2, _⟩
      rw [h2]; exact hcblk a.1 a.2
    have colrow : ∀ a b, z ∈ colS a → z ∈ rowS b → a = b := by
      intro a b hza hzb
      obtain ⟨hj, h2, h3⟩ := hza
      obtain ⟨hb1, hb2, hb3⟩ := hzb
      have h1 : b.1 = a.1 := hQav a.1 a.2 hj z.1 h3 b.1 hb1
      have hc := colblk a ⟨hj, h2, h3⟩
      have h2' : a.2 = b.2 := hblk a.2 b.2 _ hc.1 hc.2 hb2 hb3
      exact Prod.ext h1.symm h2'
    have colcol : ∀ a b, z ∈ colS a → z ∈ colS b → a = b := by
      intro a b hza hzb
      have hca := colblk a hza
      have hcb := colblk b hzb
      have h2 : a.2 = b.2 := hblk a.2 b.2 _ hca.1 hca.2 hcb.1 hcb.2
      obtain ⟨_, ha2, _⟩ := hza
      obtain ⟨_, hb2, _⟩ := hzb
      have : cfin a.1 a.2 = cfin b.1 b.2 := ha2.symm.trans hb2
      have := hidx.injective this
      simp only [Fin.mk.injEq] at this
      rw [h2] at this
      have h1 : a.1 = b.1 := Fin.ext (by omega)
      exact Prod.ext h1 h2
    rcases hza with hza | hza <;> rcases hzb with hzb | hzb
    · exact rowrow a b hza hzb
    · exact (colrow b a hzb hza).symm
    · exact colrow a b hza hzb
    · exact colcol a b hza hzb
  · -- adjacency
    have vert : ∀ a b : Fin r × Fin r, a.1.val + 1 = b.1.val → a.2 = b.2 →
        ∃ z1 ∈ β a, ∃ z2 ∈ β b, Γ.Adj z1 z2 := by
      intro a b h1 h2
      have hj : a.1.val + 1 < r := by have := b.1.isLt; omega
      refine ⟨(W a.1 a.2 hj, cfin a.1 a.2), Or.inr ⟨hj, rfl, SimpleGraph.Walk.end_mem_support _⟩,
        (x ⟨a.1.val + 1, hj⟩, cfin a.1 a.2), Or.inl ⟨?_, ?_⟩, hQadj a.1 a.2 hj⟩
      · show x ⟨a.1.val + 1, hj⟩ = x b.1
        congr 1; exact Fin.ext h1
      · rw [← h2]; exact hcblk a.1 a.2
    have horiz : ∀ a b : Fin r × Fin r, a.1 = b.1 → a.2.val + 1 = b.2.val →
        ∃ z1 ∈ β a, ∃ z2 ∈ β b, Γ.Adj z1 z2 := by
      intro a b h1 h2
      have e1 : (a.2.val + 1) * r = b.2.val * r := by rw [h2]
      have hm : (a.2.val + 1) * r < r * r := by
        rw [e1]; have := hkr b.2; have : 0 < r := by omega
        omega
      have hpos := hloblk a.2
      have hD1 : ι ((a.2.val + 1) * r) < D := hιD _ hm
      refine ⟨(x a.1, ⟨ι ((a.2.val + 1) * r) - 1, by omega⟩), Or.inl ⟨rfl, ?_, ?_⟩,
        (x a.1, ⟨ι ((a.2.val + 1) * r), hD1⟩), Or.inl ⟨by rw [h1], ?_, ?_⟩,
        hrow _ _ _ ?_⟩
      · show ι (a.2.val * r) ≤ ι ((a.2.val + 1) * r) - 1
        omega
      · show ι ((a.2.val + 1) * r) - 1 < ι ((a.2.val + 1) * r)
        omega
      · show ι (b.2.val * r) ≤ ι ((a.2.val + 1) * r)
        rw [e1]
      · show ι ((a.2.val + 1) * r) < ι ((b.2.val + 1) * r)
        rw [e1]; exact hloblk b.2
      · show ι ((a.2.val + 1) * r) - 1 + 1 = ι ((a.2.val + 1) * r)
        omega
    intro a b hab
    rcases grid_adj_cases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact vert a b h1 h2
    · obtain ⟨z1, hz1, z2, hz2, h⟩ := vert b a h1 h2.symm
      exact ⟨z2, hz2, z1, hz1, h.symm⟩
    · exact horiz a b h1 h2
    · obtain ⟨z1, hz1, z2, hz2, h⟩ := horiz b a h1.symm h2
      exact ⟨z2, hz2, z1, hz1, h.symm⟩

end ExGrid_grid_of_grill_aux

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid ExGrid_grid_of_grill_aux

theorem solution (r : ℕ) (hr : 2 ≤ r) {N D : ℕ} (hN : r ^ r + 1 ≤ N) (hD : r ^ 2 * N ^ r ≤ D)
    (Γ : SimpleGraph (Fin N × Fin D)) (hΓ : IsGrill Γ) : IsMinor (grid r) Γ := by
  have hgood : ∀ n : Fin D, ∃ x : Fin r → Fin N,
      Good (Γ.comap (fun s : Fin N => (s, n))) r x :=
    fun n => good_exists _ (hΓ.2 n) r hr (by simpa using hN)
  choose tup htup using hgood
  have hNpos : 0 < N ^ r := Nat.pow_pos (by omega)
  have hcard : Fintype.card (Fin r → Fin N) * (r * r - 1) < Fintype.card (Fin D) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h1 : N ^ r * (r * r - 1) < N ^ r * (r * r) :=
      Nat.mul_lt_mul_of_pos_left (by have : 0 < r * r := by positivity
                                     omega) hNpos
    have h2 : N ^ r * (r * r) = r ^ 2 * N ^ r := by ring
    omega
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card tup hcard
  have hy' : r * r ≤ (Finset.univ.filter (fun x => tup x = y)).card := by
    have : 0 < r * r := by positivity
    have := hy; omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hy'
  let idx := s.orderEmbOfFin hsc
  have hgoodm : ∀ m, Good (Γ.comap (fun z : Fin N => (z, idx m))) r y := by
    intro m
    have hm : idx m ∈ s := s.orderEmbOfFin_mem hsc m
    have := hs hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [← this]; exact htup _
  have hx : Function.Injective y := (hgoodm ⟨0, by positivity⟩).1
  exact grid_model (by omega) Γ hΓ.1 y hx idx idx.strictMono hgoodm
