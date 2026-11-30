-- Prove2me | solution 1 for AgnosticTNS.Aux.DFS.dfs_prefix_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:47:19.201305+00:00
-- url     : https://prove2.me/submissions/64b0c2ab-1a7f-411e-ac44-6f156e22b9df

import Mathlib
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut

namespace AgnosticTNS.Aux.DFSpf

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma tri (hT : T.IsTree) (a b c : Fin n) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin n} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : Fin n} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma exists_fst (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ c, T.Adj a c ∧ T.dist c u = m := by
  rw [SimpleGraph.dist_comm] at h
  obtain ⟨c, hc, hd⟩ := exists_pen hT h
  exact ⟨c, hc.symm, by rw [SimpleGraph.dist_comm]; exact hd⟩

lemma dist_ne_of_adj (hT : T.IsTree) (ℓ : Fin n) {u w : Fin n} (h : T.Adj u w) :
    T.dist ℓ u ≠ T.dist ℓ w := by
  intro heq
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist ℓ u
  have pp := p.isPath_of_length_eq_dist hp
  by_cases hw : w ∈ p.support
  · have hlt := p.length_takeUntil_lt_length hw h.ne.symm
    have := SimpleGraph.dist_le (p.takeUntil w hw)
    omega
  · have hq := pp.concat hw h
    obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w
    have pp2 := p2.isPath_of_length_eq_dist hp2
    have := (hT.isAcyclic.subsingleton_path ℓ w).elim ⟨_, hq⟩ ⟨_, pp2⟩
    have hl := congrArg (fun q : T.Path ℓ w => q.1.length) this
    simp only [SimpleGraph.Walk.length_concat] at hl
    omega

lemma parent_unique' (hT : T.IsTree) (ℓ : Fin n) {u w1 w2 : Fin n} (h1 : T.Adj w1 u)
    (h2 : T.Adj w2 u) (e1 : T.dist ℓ w1 + 1 = T.dist ℓ u) (e2 : T.dist ℓ w2 + 1 = T.dist ℓ u) :
    w1 = w2 := by
  obtain ⟨p1, hp1⟩ := hT.connected.exists_walk_length_eq_dist ℓ w1
  obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w2
  have nu1 : u ∉ p1.support := by
    intro hu
    have := SimpleGraph.dist_le (p1.takeUntil u hu)
    have := p1.length_takeUntil_le_length hu
    omega
  have nu2 : u ∉ p2.support := by
    intro hu
    have := SimpleGraph.dist_le (p2.takeUntil u hu)
    have := p2.length_takeUntil_le_length hu
    omega
  have q1 := (p1.isPath_of_length_eq_dist hp1).concat nu1 h1
  have q2 := (p2.isPath_of_length_eq_dist hp2).concat nu2 h2
  have := (hT.isAcyclic.subsingleton_path ℓ u).elim ⟨_, q1⟩ ⟨_, q2⟩
  have he : p1.concat h1 = p2.concat h2 := congrArg Subtype.val this
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

/-- ancestor uniqueness -/
lemma anc_unique (hT : T.IsTree) (ℓ : Fin n) : ∀ (m : ℕ) (u a b : Fin n),
    T.dist a u = m → T.dist b u = m → T.dist ℓ a = T.dist ℓ b →
    T.dist ℓ u = T.dist ℓ a + m → a = b := by
  intro m
  induction m with
  | zero =>
    intro u a b ha hb _ _
    rw [dist_zero_iff hT] at ha hb; rw [ha, hb]
  | succ m ih =>
    intro u a b ha hb hab hu
    obtain ⟨wa, hwa, hda⟩ := exists_pen hT ha
    obtain ⟨wb, hwb, hdb⟩ := exists_pen hT hb
    have t1 := tri hT ℓ a wa
    have t2 := tri hT ℓ wa u
    rw [dist_adj hwa] at t2
    have t3 := tri hT ℓ b wb
    have t4 := tri hT ℓ wb u
    rw [dist_adj hwb] at t4
    have ea : T.dist ℓ wa + 1 = T.dist ℓ u := by omega
    have eb : T.dist ℓ wb + 1 = T.dist ℓ u := by omega
    have hw := parent_unique' hT ℓ hwa hwb ea eb
    subst hw
    exact ih wa a b hda hdb hab (by omega)


lemma anc_inj (hT : T.IsTree) (ℓ x a b : Fin n)
    (ha : T.dist ℓ x = T.dist ℓ a + T.dist a x) (hb : T.dist ℓ x = T.dist ℓ b + T.dist b x)
    (hab : T.dist ℓ a = T.dist ℓ b) : a = b :=
  anc_unique hT ℓ (T.dist a x) x a b rfl (by omega) hab ha

theorem main (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : Fin n)
    (π : Equiv.Perm (Fin n)) (b h : ℕ)
    (hdfs : ∀ u w : Fin n, T.dist ℓ w = T.dist ℓ u + T.dist u w ↔
      (π u ≤ π w ∧ (π w : ℕ) < (π u : ℕ) +
        (Finset.univ.filter fun x => T.dist ℓ x = T.dist ℓ u + T.dist u x).card))
    (hb : ∀ u : Fin n,
      (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card ≤ b)
    (hh : ∀ v : Fin n, T.dist ℓ v ≤ h) :
    ∀ j : Fin n, (cut T (Finset.univ.filter fun v => π v ≤ j)).card ≤ (h + 1) * b := by
  intro j
  classical
  set x := π.symm j with hx
  have hxj : π x = j := by simp [hx]
  set A : Finset (Fin n) := Finset.univ.filter fun u => T.dist ℓ x = T.dist ℓ u + T.dist u x
    with hA
  set ch : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1 with hch
  set B : Finset (Sym2 (Fin n)) := A.biUnion fun u => (ch u).image fun v => s(u, v) with hB
  -- step 1: |A| ≤ h+1
  have hAcard : A.card ≤ h + 1 := by
    have := Finset.card_le_card_of_injOn (fun u => T.dist ℓ u) (s := A) (t := Finset.range (h + 1))
      (by intro u _; simp only [Finset.coe_range, Set.mem_Iio]; have := hh u; omega)
      (by
        intro a ha c hc hac
        simp only [hA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
        exact anc_inj hT ℓ x a c ha hc hac)
    simpa using this
  -- step 2: |B| ≤ (h+1) b
  have hBcard : B.card ≤ (h + 1) * b := by
    calc B.card ≤ ∑ u ∈ A, ((ch u).image fun v => s(u, v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A, b := Finset.sum_le_sum fun u _ => (Finset.card_image_le).trans (hb u)
      _ = A.card * b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (h + 1) * b := Nat.mul_le_mul_right _ hAcard
  -- step 3: cut ↪ B
  have hsub : (cut T (Finset.univ.filter fun v => π v ≤ j)).map
      (Function.Embedding.subtype _) ⊆ B := by
    intro e he
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at he
    obtain ⟨e', he', rfl⟩ := he
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨u, hu, v, hv, huv⟩ := he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu hv
    have hadj : T.Adj u v := by
      have := e'.2; rw [huv] at this; exact this
    have hne := dist_ne_of_adj hT ℓ hadj
    rcases SimpleGraph.Adj.diff_dist_adj (u := ℓ) hadj with hd | hd | hd
    · exact absurd hd hne.symm
    · -- v child of u
      have hvs : T.dist ℓ v = T.dist ℓ u + T.dist u v := by rw [dist_adj hadj]; exact hd
      obtain ⟨h1, h2⟩ := (hdfs u v).1 hvs
      have hxA : u ∈ A := by
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
        apply (hdfs u x).2
        refine ⟨by rw [hxj]; exact hu, ?_⟩
        rw [hxj]
        have : (j : ℕ) < (π v : ℕ) := hv
        omega
      rw [huv, hB, Finset.mem_biUnion]
      refine ⟨u, hxA, Finset.mem_image.2 ⟨v, ?_, rfl⟩⟩
      simp only [hch, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj, hd⟩
    · -- u child of v: contradiction
      exfalso
      have hus : T.dist ℓ u = T.dist ℓ v + T.dist v u := by
        rw [dist_adj hadj.symm]
        rcases Nat.eq_zero_or_pos (T.dist ℓ u) with h0 | h0
        · exact absurd (by omega) hne
        · omega
      obtain ⟨h1, _⟩ := (hdfs v u).1 hus
      exact absurd (lt_of_lt_of_le hv (h1.trans hu)) (lt_irrefl _)
  calc (cut T (Finset.univ.filter fun v => π v ≤ j)).card
      = ((cut T (Finset.univ.filter fun v => π v ≤ j)).map
          (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ (h + 1) * b := hBcard

end AgnosticTNS.Aux.DFSpf

open AgnosticTNS

theorem solution {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : Fin n)
    (π : Equiv.Perm (Fin n)) (b h : ℕ)
    (hdfs : ∀ u w : Fin n, T.dist ℓ w = T.dist ℓ u + T.dist u w ↔
      (π u ≤ π w ∧ (π w : ℕ) < (π u : ℕ) +
        (Finset.univ.filter fun x => T.dist ℓ x = T.dist ℓ u + T.dist u x).card))
    (hb : ∀ u : Fin n,
      (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card ≤ b)
    (hh : ∀ v : Fin n, T.dist ℓ v ≤ h) :
    ∀ j : Fin n, (cut T (Finset.univ.filter fun v => π v ≤ j)).card ≤ (h + 1) * b :=
  AgnosticTNS.Aux.DFSpf.main T hT ℓ π b h hdfs hb hh
